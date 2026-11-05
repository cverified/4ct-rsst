# The sample programs (assembled, checked against the subset, linked with
# the wrapper) and the introduction.
#   make          programs, intro.pdf and chart.pdf
#   make run      run all programs
#   make test     run all programs and compare with the expected output
#   make check    test, and check the chart: code blocks (assembled, in the
#                 subset, routines run against Python), panels (no overflow)
#   make clean

PROGS = 01-answer 02-constant 03-sum 04-array 05-gcd 06-factorial \
        07-popcount 08-signed

# the expected output of each program, in the order of PROGS
EXPECTED = 42 81985529216486895 5050 159 21 2432902008176640000 32 3

.SUFFIXES:
.PHONY: all run test check clean

all: $(PROGS) intro.pdf chart.pdf

%.o: %.s
	as -o $@ $<

$(PROGS): %: %.o wrapper.o insubset.py
	python3 -I insubset.py $<
	ld -o $@ wrapper.o $<

run: $(PROGS)
	@for p in $(PROGS); do echo "$$p: $$(./$$p)"; done

test: $(PROGS)
	@set -- $(EXPECTED); fail=0; \
	for p in $(PROGS); do \
	  out=$$(./$$p); \
	  if [ "$$out" = "$$1" ]; then echo "$$p: $$out ok"; \
	  else echo "$$p: $$out, expected $$1"; fail=1; fi; \
	  shift; \
	done; exit $$fail

check: test wrapper.o chart.pdf
	python3 -I blockcheck.py
	python3 -I panelcheck.py chart.pdf

# the generated parts of the chart (the encodings checked against the
# assembler)
GEN = chart-enc.tex chart-fmt.tex chart-ascii.tex

$(GEN) &: chartgen.py
	python3 -I chartgen.py

intro.pdf: intro.tex chart-body.tex $(GEN) wrapper.s \
           $(addsuffix .s,$(PROGS)) notsubset.s
	pdflatex -interaction=nonstopmode intro.tex > /dev/null
	pdflatex -interaction=nonstopmode intro.tex > /dev/null

chart.pdf: chart.tex chart-body.tex $(GEN)
	pdflatex -interaction=nonstopmode chart.tex > /dev/null
	pdflatex -interaction=nonstopmode chart.tex > /dev/null

clean:
	rm -f $(PROGS) *.o intro.pdf intro.aux intro.log intro.out \
	  chart.pdf chart.aux chart.log $(GEN)
