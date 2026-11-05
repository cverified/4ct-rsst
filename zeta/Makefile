# The first m bits of the imaginary part of the n-th zero of zeta:
# zeta.c (the restricted C program, n = 10 and m = 100 in the array
# initializer) compiled by tools/cc.py and by gcc.
#   make        build/zeta (cc.py) and build/zeta-gcc (gcc -O2)
#   make run    run both for n = 10, m = 100
#   make test   compare both with mpmath for many n and m
#   make time   time both (user time, minimum of 5 runs)

CCPY = ../tools/cc.py
LINK = ../machine/aarch64/link.ld

.PHONY: all run test time clean

all: build/zeta build/zeta-gcc

build:
	mkdir -p build

build/wrapper.o: wrapper.s | build
	as -o $@ $<

build/zeta: zeta.c $(CCPY) build/wrapper.o $(LINK)
	python3 -I $(CCPY) --three-reg zeta.c $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(LINK) -o $@ build/wrapper.o $@.o
	rm -f $@.o

build/zeta-gcc: driver.c zeta.c | build
	gcc -O2 -std=gnu89 -Wall -o $@ driver.c

run: all
	./build/zeta | python3 zbits.py
	./build/zeta-gcc 10 100

test: all
	python3 test.py

time: all
	python3 timeit.py

clean:
	rm -rf build
