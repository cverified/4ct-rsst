I want to port the reducibility C program for the 4CT proof
by RSST to a small subset of C.  Or rather: two subsets of C,
a 32 bit and a 64 bit variant.  The only datatype in this
subset is "unsigned" and the only memory is local variables
of functions and one large static array.  That static array
may have an initializer (this is how the input data, i.e.,
the configurations, get into the program).  I have more
plans after, but for now I would like to know the runtimes
of the original program and the 32- and 64-bit ports.
The ports should be spartan: no comments or input/output,
the program just should do the check.

Of the two RSST programs (reducibility and unavoidability)
only the reducibility one, reduce.c, is of interest for now:
it is the heavy one.

For understanding how the program works there are two
papers by RSST: a shorter published one (ERA-AMS 1996, 9
pages) and a longer one with more details (JCTB 1997, 43
pages).  Besides these there is the documentation of the
program itself (reduce.tex, arXiv:1401.6481) and a survey
by Thomas (Notices AMS 1998, 26 pages).  All of this,
the original programs and their data are in rsst/ (see
REMARKS.md for where they came from).
