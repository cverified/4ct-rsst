# Open questions

Proposal (your suggestion): two layers.  (1) A simple semantics for the
rule, on the actual AArch64 instruction words of our subset, everything
nums (words as numbers < 2^64), decoding by DIV/MOD; this is what the
activation checks.  (2) A faithful HOL Light transliteration of the L3
arm8 fragment (:64 word, byte memory, L3's decoder chain) with a proved
theorem that every step of (1) is matched by an arm8 Next step on
related states; not trusted, not needed by the rule.

1. Memory in the simple semantics: (a) code separate (a list of
   instruction words at address c, read-only, the pc an address in it)
   and data memory as 64-bit words with aligned 8-byte accesses only;
   (b) one byte memory for code and data, like the real machine.  (a) is
   simpler to evaluate and to state theorems about, (b) is closer to
   arm8.  I suggest (a).

Answer:

2. Order of work: (a) first (1) with the rule, cc.py, the example, the
   tests and the 4CT run, then (2); (b) both together.  I suggest (a).

Answer:
