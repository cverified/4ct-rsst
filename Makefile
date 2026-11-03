CC = gcc
OPT = -O2
WARN = -std=c99 -pedantic -Wall -Wextra -Werror
CONF = rsst/reduce/unavoidable.conf
SIZE = 1000000
FASTSIZE = 64400000
LISTSIZE = 10000000
SWEEPSIZE = 10000000
WORKSIZE = 39400000

all: build/orig build/reduce32 build/reduce64 port/reducefast.c \
  port/reducelist.c port/reducesweep.c port/reducework.c

build:
	mkdir -p build

build/orig: rsst/reduce/reduce.c | build
	$(CC) $(OPT) -std=gnu89 -w -o $@ $<

port/reduce.c: tools/mkport.py port/src/common.c port/src/straight.c $(CONF)
	python3 -I tools/mkport.py $(CONF) $(SIZE) $@ \
	  port/src/common.c port/src/straight.c

port/reducefast.c: tools/mkport.py port/src/common.c port/src/fast.c $(CONF)
	python3 -I tools/mkport.py $(CONF) $(FASTSIZE) $@ \
	  port/src/common.c port/src/fast.c

port/reducelist.c: tools/mkport.py port/src/common.c port/src/list.c $(CONF)
	python3 -I tools/mkport.py $(CONF) $(LISTSIZE) $@ \
	  port/src/common.c port/src/list.c

port/reducesweep.c: tools/mkport.py port/src/common.c port/src/sweep.c \
  $(CONF)
	python3 -I tools/mkport.py $(CONF) $(SWEEPSIZE) $@ \
	  port/src/common.c port/src/sweep.c

port/reducework.c: tools/mkport.py port/src/common.c port/src/work.c \
  $(CONF)
	python3 -I tools/mkport.py $(CONF) $(WORKSIZE) $@ \
	  port/src/common.c port/src/work.c

build/reduce32: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

build/reduce64: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

fast: port/reducefast.c | build
	$(CC) $(OPT) $(WARN) -o build/fast32 $<
	/usr/bin/time -f '%U s user, %M KB' build/fast32; \
	  r=$$?; rm -f build/fast32; echo "exit $$r"; exit $$r

build/list32: port/reducelist.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

build/sweep32: port/reducesweep.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

sweep: build/sweep32
	/usr/bin/time -f '%U s user, %M KB' build/sweep32; \
	  r=$$?; rm -f build/sweep32; echo "exit $$r"; exit $$r

build/work32: port/reducework.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

work: build/work32
	/usr/bin/time -f '%U s user, %M KB' build/work32; \
	  r=$$?; rm -f build/work32; echo "exit $$r"; exit $$r

list: build/list32
	/usr/bin/time -f '%U s user, %M KB' build/list32; \
	  r=$$?; rm -f build/list32; echo "exit $$r"; exit $$r

check: all
	tools/check.sh

time: all build/list32 build/sweep32
	tools/timeit.sh; r=$$?; rm -f build/list32 build/sweep32; exit $$r

clean:
	rm -rf build

.PHONY: all check time fast list sweep work clean
