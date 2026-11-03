CC = gcc
OPT = -O2
WARN = -std=c99 -pedantic -Wall -Wextra -Werror

all: build/orig build/reduce32 build/reduce64

build:
	mkdir -p build

build/orig: rsst/reduce/reduce.c | build
	$(CC) $(OPT) -std=gnu89 -w -o $@ $<

port/reduce.c: tools/mkport.py port/code.c rsst/reduce/unavoidable.conf
	python3 -I tools/mkport.py rsst/reduce/unavoidable.conf port/code.c $@

build/reduce32: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -o $@ $<

build/reduce64: port/reduce.c | build
	$(CC) $(OPT) $(WARN) -D'unsigned=unsigned long' -o $@ $<

check: all
	tools/check.sh

time: all
	tools/timeit.sh

clean:
	rm -rf build

.PHONY: all check time clean
