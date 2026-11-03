# Benchmark of the exported CV reducibility check in Poly/ML, MLton,
# CakeML and OCaml.  `make` builds, `make time` times (N iterations of
# the three checks, user time, minimum of 3 runs).

SRC = ../standalone-sml
B = build
N = 20000
CAKE = ../cake
CAKEFFI = ../basis_ffi.c
CAKEFLAGS = --target=arm8

all: $(B)/bench-poly $(B)/bench-mlton $(B)/bench-ocaml \
  $(B)/bench-ocamlfast $(B)/bench-cake

$(B):
	mkdir -p $(B)

$(B)/cv.sml: gen.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen.py $(SRC)/fourcolor-cv.sml $@
$(B)/cv.cml: gen.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen.py $(SRC)/fourcolor-cv.sml $@
$(B)/cv.ml: gen.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen.py $(SRC)/fourcolor-cv.sml $@

$(B)/poly.sml: $(SRC)/cv-runtime.sml $(B)/cv.sml main.sml
	cat $^ > $@
$(B)/bench-poly: $(B)/poly.sml
	polyc -o $@ $<

$(B)/mlton.sml: $(SRC)/cv-runtime.sml $(B)/cv.sml main.sml
	cat $^ > $@
	echo 'val _ = main ();' >> $@
$(B)/bench-mlton: $(B)/mlton.sml
	mlton -output $@ $<

$(B)/bench.ml: cv_runtime.ml $(B)/cv.ml main.ml
	cat $^ > $@
$(B)/bench-ocaml: $(B)/bench.ml
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg \
	  -o bench-ocaml bench.ml

$(B)/benchfast.ml: cv_runtime_fast.ml $(B)/cv.ml main.ml
	cat $^ > $@
$(B)/bench-ocamlfast: $(B)/benchfast.ml
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg \
	  -o bench-ocamlfast benchfast.ml

$(B)/bench.cml: cv-runtime.cml $(B)/cv.cml main.cml
	cat $^ > $@
$(B)/bench-cake.S: $(B)/bench.cml
	$(CAKE) $(CAKEFLAGS) < $< > $@
$(B)/bench-cake: $(B)/bench-cake.S $(CAKEFFI)
	gcc -O2 -o $@ $^ -lm

time: all
	./time.sh $(N)

clean:
	rm -rf $(B)

.PHONY: all time clean
