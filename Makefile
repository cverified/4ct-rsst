CC = gcc
OPT = -O2
WARN = -std=c99 -pedantic -Wall -Wextra -Werror
CONF = rsst/reduce/unavoidable.conf
SIZE = 1000000
FASTSIZE = 64400000

all: build/orig build/reduce32 build/reduce64 port/reducefast.c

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

build/reduce32: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

build/reduce64: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

fast: port/reducefast.c | build
	$(CC) $(OPT) $(WARN) -o build/fast32 $<
	/usr/bin/time -f '%U s user, %M KB' build/fast32; \
	  r=$$?; rm -f build/fast32; echo "exit $$r"; exit $$r

check: all
	tools/check.sh

time: all
	tools/timeit.sh

clean:
	rm -rf build

.PHONY: all check time fast clean
