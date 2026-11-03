# Benchmark of the exported CV reducibility check in Poly/ML, MLton,
# CakeML and OCaml, and of Candle's compute interpreter running it in
# Poly/ML, MLton and CakeML.  `make` builds, `make time` times (N, for the
# interpreters NI, rounds of the three checks; user time, minimum of 3
# runs).

SRC = ../standalone-sml
B = build
N = 20000
NI = 2000
CAKE = ../cake
CAKEFFI = ../basis_ffi.c
CAKEFLAGS = --target=arm8

INTERP = $(B)/interp-poly $(B)/interp-mlton $(B)/interp-ocaml \
  $(B)/interp-ocamlfast $(B)/interp-cake

all: $(INTERP) $(B)/bench-poly $(B)/bench-mlton $(B)/bench-ocaml \
  $(B)/bench-ocamlfast $(B)/bench-cake $(B)/bench-cakeopt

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
$(B)/bench-cakeopt.S: $(B)/bench.cml
	$(CAKE) $(CAKEFLAGS) --inline_size=200 < $< > $@
$(B)/bench-cakeopt: $(B)/bench-cakeopt.S $(CAKEFFI)
	gcc -O2 -o $@ $^ -lm

$(B)/ce.sml: gen_ce.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen_ce.py $(SRC)/fourcolor-cv.sml $@
$(B)/ce.cml: gen_ce.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen_ce.py $(SRC)/fourcolor-cv.sml $@

$(B)/interp-poly.sml: interp.sml $(B)/ce.sml interp-main.sml
	cat $^ > $@
$(B)/interp-poly: $(B)/interp-poly.sml
	polyc -o $@ $<

$(B)/interp-mlton.sml: interp.sml $(B)/ce.sml interp-main.sml
	cat $^ > $@
	echo 'val _ = main ();' >> $@
$(B)/interp-mlton: $(B)/interp-mlton.sml
	mlton -output $@ $<

$(B)/ce.ml: gen_ce.py $(SRC)/fourcolor-cv.sml | $(B)
	python3 gen_ce.py $(SRC)/fourcolor-cv.sml $@
$(B)/interp_ocaml.ml: interp_z.ml interp.ml $(B)/ce.ml interp_main.ml
	cat $^ > $@
$(B)/interp-ocaml: $(B)/interp_ocaml.ml
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg \
	  -o interp-ocaml interp_ocaml.ml
$(B)/interp_ocamlfast.ml: interp_zfast.ml interp.ml $(B)/ce.ml interp_main.ml
	cat $^ > $@
$(B)/interp-ocamlfast: $(B)/interp_ocamlfast.ml
	cd $(B) && ocamlfind ocamlopt -package zarith -linkpkg \
	  -o interp-ocamlfast interp_ocamlfast.ml

$(B)/interp.cml: interp.cml $(B)/ce.cml interp-main.cml
	cat $^ > $@
$(B)/interp-cake.S: $(B)/interp.cml
	$(CAKE) $(CAKEFLAGS) < $< > $@
$(B)/interp-cake: $(B)/interp-cake.S $(CAKEFFI)
	gcc -O2 -o $@ $^ -lm

time: all
	./time.sh $(N) poly mlton ocaml ocamlfast cake cakeopt
	./time.sh $(NI) interp-poly interp-mlton interp-ocaml interp-ocamlfast \
	  interp-cake

clean:
	rm -rf $(B)

.PHONY: all time clean
