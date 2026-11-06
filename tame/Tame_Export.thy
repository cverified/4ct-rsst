(* The code equations of the computation of the Flyspeck-Tame entry of
   the AFP (Computation/ArchComp.thy: samet (tameEnumFilter p) Tri etc.,
   and pre_iso_test), written to code_thms.txt (as by code_thms), and the
   SML code Isabelle generates from them (export_code, in build/tame/code
   by make).  Nothing is computed here.  The definitions are as in
   ArchCompProps, but importing only ArchCompAux (no proof theories), so
   the proof obligations of the interpretation are skipped (sorry; the
   session has quick_and_dirty). *)

theory Tame_Export
imports "Flyspeck-Tame.ArchCompAux"
begin

global_interpretation set_mod_trie:
  set_mod_maps "Trie None []" update_trie lookup_tries invar_trie "(\<simeq>)"
    iso_test pre_iso_test hash
  defines insert_mod_trie =
    "set_mod_maps.insert_mod update_trie lookup_tries iso_test hash"
  and worklist_tree_coll_trie =
    "set_modulo.worklist_tree_coll (Trie None []) insert_mod_trie"
  and worklist_tree_coll_aux_trie =
    "set_modulo.worklist_tree_coll_aux insert_mod_trie"
  and insert_mod2_trie = "set_modulo.insert_mod2 insert_mod_trie"
  sorry

definition enum_filter_finals ::
  "(graph \<Rightarrow> graph list) \<Rightarrow> graph list
   \<Rightarrow> (nat,nat fgraph) tries option" where
"enum_filter_finals succs =
   set_mod_trie.worklist_tree_coll succs final fgraph"

definition tameEnumFilter ::
  "nat \<Rightarrow> (nat,nat fgraph)tries option" where
"tameEnumFilter p = enum_filter_finals (next_tame p) [Seed p]"

ML \<open>
let
  val ctxt = \<^context>;
  val consts = [\<^const_name>\<open>tameEnumFilter\<close>,
    \<^const_name>\<open>samet\<close>,
    \<^const_name>\<open>pre_iso_test\<close>];
  val {eqngr, ...} =
    Code_Preproc.obtain true {ctxt = ctxt, consts = consts, terms = []};
  val all = Graph.all_succs eqngr consts;
  val gr = Graph.restrict (member (op =) all) eqngr;
  val s = Pretty.pure_string_of (Code_Preproc.pretty ctxt gr);
  val dir = Resources.master_directory \<^theory>;
in
  File.write (Path.append dir (Path.explode "code_thms.txt")) s
end
\<close>

export_code tameEnumFilter samet pre_iso_test nat_of_integer
  in SML module_name Tame file_prefix tame

end
