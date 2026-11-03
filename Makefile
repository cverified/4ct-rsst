CC = gcc
OPT = -O2
WARN = -std=c99 -pedantic -Wall -Wextra -Werror
CONF = rsst/reduce/unavoidable.conf
MKPORT = python3 -I tools/mkport.py $(CONF)
SRC = port/src
WRAP = machine/aarch64

# generated single-file C ports: live accessors + common part + variant
GEN = port/reducestraight.c port/reducestraightpacked.c \
  port/reducelist.c port/reducesweep.c port/reducework.c port/reducefast.c
# machine code (AArch64), compiled from the C ports by tools/cc.py
MACHINE = build/m/straight build/m/straightpacked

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

port/reducework.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/work.c $(CONF)
	$(MKPORT) 39400000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/work.c

port/reducefast.c: tools/mkport.py $(SRC)/live.c $(SRC)/common.c \
  $(SRC)/fast.c $(CONF)
	$(MKPORT) 64400000 $@ $(SRC)/live.c $(SRC)/common.c $(SRC)/fast.c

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
	python3 -I tools/cc.py $< $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(WRAP)/link.ld -o $@ build/m/wrapper.o $@.o
	rm -f $@.o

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

build/list32: port/reducelist.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

list: build/list32
	/usr/bin/time -f '%U s user, %M KB' build/list32; \
	  r=$$?; rm -f build/list32; echo "exit $$r"; exit $$r

check: all
	tools/check.sh

time: all build/list32 build/sweep32
	tools/timeit.sh; r=$$?; rm -f build/list32 build/sweep32; exit $$r

clean:
	rm -rf build

.PHONY: all check time fast work sweep list clean
