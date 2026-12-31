CC = gcc
OPT = -O2
WARN = -std=c99 -pedantic -Wall -Wextra -Werror
CONF = rsst/reduce/unavoidable.conf
PRESENT = $(wildcard rsst/discharge/present*)
MKPORT = python3 -I tools/mkport.py $(CONF)
SRC = port/src
WRAP = machine/aarch64

# generated single-file C ports: live accessors + common part + variant
GEN = port/reducestraight.c port/reducestraightpacked.c \
  port/reducelist.c port/reducesweep.c port/reducesweeppacked.c \
  port/reducework.c port/reducefast.c port/reduceverified.c \
  port/reducecartwheel.c
# machine code (AArch64), compiled from the C ports by tools/cc.py (also
# the program for the HOL Light rule ARM_COMPUTE in build/m/*.hol)
MACHINE = build/m/straight build/m/straightpacked build/m/sweep \
  build/m/sweeppacked build/m/verified build/m/cartwheel
# C programs with a big initialized array (large executables): built for
# timing only and removed afterwards
BIG = build/list32 build/sweep32 build/sweep64 build/sweeppacked64

all: build/orig build/reduce32 build/reduce64 build/straightpacked64 \
  $(GEN) $(MACHINE)

build build/m:
	mkdir -p $@

build/orig: rsst/reduce/reduce.c | build
	$(CC) $(OPT) -std=gnu89 -w -o $@ $<

port/reducestraight.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/straight.c $(CONF)
	$(MKPORT) 1000000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/straight.c

port/reducestraightpacked.c: tools/mkport.py $(SRC)/livepacked.c \
  $(SRC)/common.c $(SRC)/straightpacked.c $(CONF)
	$(MKPORT) 1000000 $@ $(SRC)/livepacked.c $(SRC)/common.c \
	  $(SRC)/straightpacked.c

port/reducelist.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/list.c $(CONF)
	$(MKPORT) 10000000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/list.c

port/reducesweep.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/sweep.c $(CONF)
	$(MKPORT) 10000000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/sweep.c

port/reducesweeppacked.c: tools/mkport.py $(SRC)/live32.c $(SRC)/common.c \
  $(SRC)/sweeppacked.c $(CONF)
	$(MKPORT) 10000000 $@ $(SRC)/live32.c $(SRC)/common.c \
	  $(SRC)/sweeppacked.c

port/reducework.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/work.c $(CONF)
	$(MKPORT) 39400000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/work.c

port/reducefast.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/fast.c $(CONF)
	$(MKPORT) 64400000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/fast.c

# the program that is proved correct in hol/ (and the numbering of the edges
# of the configurations, for hol/tables.ml)
port/reduceverified.c build/m/verified.edges &: tools/mkverified.py \
  tools/rsstdata.py $(SRC)/verified.c $(CONF) | build/m
	python3 tools/mkverified.py 35000000 port/reduceverified.c \
	  $(SRC)/verified.c build/m/verified.edges

# the discharging program, (4.4) of RSST, for hol/ (and the vertices in the
# slots of the configurations, for hol/rsst_entry.ml)
port/reducecartwheel.c build/m/cartwheel.slots &: tools/mkcartwheel.py \
  tools/rsstdata.py $(SRC)/cartwheel.c $(CONF) rsst/discharge/rules \
  $(PRESENT) | build/m
	python3 tools/mkcartwheel.py 280000 port/reducecartwheel.c \
	  $(SRC)/cartwheel.c build/m/cartwheel.slots

build/reduce32: port/reducestraight.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

build/reduce64: port/reducestraight.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

build/straightpacked64: port/reducestraightpacked.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

build/m/wrapper.o: $(WRAP)/wrapper.s | build/m
	as -o $@ $<

build/m/%: port/reduce%.c tools/cc.py build/m/wrapper.o $(WRAP)/link.ld \
  | build/m
	python3 -I tools/cc.py --hol $@.hol $< $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(WRAP)/link.ld -o $@ build/m/wrapper.o $@.o
	rm -f $@.o

# the inner loop of this one is written by hand
build/m/verified: port/reduceverified.c tools/cc.py build/m/wrapper.o \
  $(WRAP)/check.s $(WRAP)/link.ld | build/m
	python3 -I tools/cc.py --asm $(WRAP)/check.s --hol $@.hol $< $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(WRAP)/link.ld -o $@ build/m/wrapper.o $@.o
	rm -f $@.o

# human-readable activation conditions of the HOL Light rule ARM_COMPUTE
doc: doc/armspec.pdf

# intro/insubset.py against ARM_DECODE in HOL Light (a few minutes)
decodecheck:
	python3 -I tools/decodecheck.py

doc/armspec.pdf: tools/armspec.py hol/arm_rule.ml hol/arm_machine.ml
	python3 -I tools/armspec.py hol/arm_rule.ml hol/arm_machine.ml \
	  doc/armspec.tex
	cd doc && pdflatex -interaction=nonstopmode armspec.tex > /dev/null && \
	  pdflatex -interaction=nonstopmode armspec.tex > /dev/null

build/fast32: port/reducefast.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

fast: build/fast32
	/usr/bin/time -f '%U s user, %M KB' build/fast32; \
	  r=$$?; rm -f build/fast32; echo "exit $$r"; exit $$r

build/work32: port/reducework.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

work: build/work32
	/usr/bin/time -f '%U s user, %M KB' build/work32; \
	  r=$$?; rm -f build/work32; echo "exit $$r"; exit $$r

build/sweep32: port/reducesweep.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

sweep: build/sweep32
	/usr/bin/time -f '%U s user, %M KB' build/sweep32; \
	  r=$$?; rm -f build/sweep32; echo "exit $$r"; exit $$r

build/sweep64: port/reducesweep.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

build/sweeppacked64: port/reducesweeppacked.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

build/list32: port/reducelist.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

list: build/list32
	/usr/bin/time -f '%U s user, %M KB' build/list32; \
	  r=$$?; rm -f build/list32; echo "exit $$r"; exit $$r

check: all
	tools/check.sh

time: all $(BIG)
	tools/timeit.sh; r=$$?; rm -f $(BIG); exit $$r

clean:
	rm -rf build

.PHONY: all check time fast work sweep list clean doc decodecheck
