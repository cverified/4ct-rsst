# Open questions

The simple layer is done (rule, activation, PDF, test, example with
relocatable proofs, 4CT run).  Next is the faithful layer: a HOL Light
version of the HOL4 L3 arm8 fragment, and a proved theorem that every
step of the simple semantics is matched by an arm8 step.

1. How literal should the HOL Light version of the L3 definitions be?
   The L3 model does much of its bit manipulation on bit lists (HOL4's
   bitstring theory: v2w, w2v, field, PAD_LEFT, rotate, replicate,
   boolify32 in Decode, DecodeBitMasks built from Ones/Replicate).
   (a) Literal: the same functions with the same structure, including
   HOL Light counterparts of the bitstring functions (lists of bools)
   and HOL4's word operations mapped to HOL Light's `:N word` ones; the
   decoder is L3's if-chain over the 32 bits.  Relating it to HOL4 is
   then a one-to-one comparison of definitions; the relation to the
   simple layer is more work.  (b) Word level: the same functions and
   structure, but the bit-list manipulations written with HOL Light
   word operations (word_subword, word_join, ...), so that the
   comparison with HOL4 needs small lemmas (e.g. that a v2w of bits
   is a word_subword).  I suggest (a), since the point of this layer
   is to be obviously the HOL4 semantics; either way HOL4 can evaluate
   the L3 model, so both can be tested against it on many instruction
   words and states.

Answer:
