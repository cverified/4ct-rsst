# Open questions

1. How literal should the HOL Light version of the L3 arm8 fragment be
   (the faithful layer, related to the simple layer by a proof)?
   (a) Literal: L3's functions with the same structure, including HOL
   Light counterparts of HOL4's bitstring functions on bool lists (v2w,
   w2v, field, PAD_LEFT, Replicate, ...) and of the state-passing
   style; the decoder is L3's match over the 32 bits.
   (b) Word level: the same functions and structure, but the bit-list
   manipulations written with HOL Light's word operations
   (word_subword, word_join, ...).

   Considerations:
   - There are three objects: the HOL4 model (the reference, what
     CakeML uses), the faithful HOL Light layer, and the simple layer.
     Faithful to simple is a HOL Light proof.  HOL4 to faithful is
     only checked by reading and by testing against HOL4 as an oracle,
     until the Candle conservativity proof covers it.  So every
     difference between HOL4 and the faithful layer is trusted.
     Under (a) that link is a one-to-one comparison of definitions,
     possibly even produced mechanically from the L3 output.  Under
     (b) each rewritten piece is a claim like "this v2w of bits is
     this word_subword", to check by eye or prove in HOL4.
   - For Candle the gap has to be closed in HOL4 anyway.  A syntactic
     image of the HOL4 terms (fixed mapping of constants and types)
     might be handled by one general translation argument, and pieces
     rewritten by hand would each need their own lemma.
   - Effort: (a) needs bitstring infrastructure in HOL Light and
     lemmas from it to words/nums for the relation proof; (b) is
     shorter, and HOL Light's word library and automation (WORD_BLAST,
     BITBLAST) apply directly.  Under (a) that work moves into the
     formal relation proof, where mistakes are caught, instead of
     into the trusted transcription.
   - Some deviation is unavoidable in both: HOL4 records (the state)
     become a define_type with accessors, and only the fragment is
     transcribed (instruction classes outside the subset end in a
     "not decoded" case).
   - Evaluation of bit lists in HOL Light is slower, but only tests
     evaluate this layer; the rule never does.

   I suggest (a): the point of this layer is to be obviously the HOL4
   semantics, and the formal relation proof can absorb the complexity.

Answer:
