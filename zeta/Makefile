# The first m bits of the imaginary part of the n-th zero of zeta:
# zeta.c (the restricted C program, n = 10 and m = 100 in the array
# initializer; 32-bit limbs) and zeta64.c (64-bit limbs, the builtins
# mulhi and carry) compiled by tools/cc.py and by gcc.
#   make        build/zeta, build/zeta64 (cc.py) and build/zeta-gcc,
#               build/zeta64-gcc (gcc -O2)
#   make run    run all four for n = 10, m = 100
#   make test   compare them with mpmath for many n and m
#   make time   time cc.py, cc.py with mpmul by hand (hand/), gcc and
#               clang for both (bench.py, a few minutes)

CCPY = ../tools/cc.py
LINK = ../machine/aarch64/link.ld

.PHONY: all run test time clean

all: build/zeta build/zeta-gcc build/zeta64 build/zeta64-gcc

build:
	mkdir -p build

build/wrapper.o: wrapper.s | build
	as -o $@ $<

build/zeta: zeta.c $(CCPY) build/wrapper.o $(LINK)
	python3 -I $(CCPY) zeta.c $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(LINK) -o $@ build/wrapper.o $@.o
	rm -f $@.o

build/zeta-gcc: driver.c zeta.c | build
	gcc -O2 -std=gnu89 -Wall -o $@ driver.c

build/zeta64: zeta64.c $(CCPY) build/wrapper.o $(LINK)
	python3 -I $(CCPY) zeta64.c $@.s $@.asm
	as -o $@.o $@.s
	ld -static -T $(LINK) -o $@ build/wrapper.o $@.o
	rm -f $@.o

build/zeta64-gcc: driver64.c zeta64.c | build
	gcc -O2 -std=gnu89 -Wall -o $@ driver64.c

run: all
	./build/zeta | python3 zbits.py
	./build/zeta-gcc 10 100
	./build/zeta64 | python3 zbits.py
	./build/zeta64-gcc 10 100

test: all
	python3 test.py
	python3 test.py 64

time: all
	python3 bench.py

clean:
	rm -rf build
