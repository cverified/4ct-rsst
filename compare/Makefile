comparison.pdf: comparison.tex
	pdflatex -interaction=nonstopmode -halt-on-error comparison.tex >/dev/null
	pdflatex -interaction=nonstopmode -halt-on-error comparison.tex >/dev/null
	! grep -E "Warning|Overfull|Underfull" comparison.log

clean:
	rm -f comparison.aux comparison.log comparison.out comparison.pdf
