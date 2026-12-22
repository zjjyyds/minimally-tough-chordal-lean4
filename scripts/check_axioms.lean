import ChordalToughness

/-!
# Axiom Audit

Verifies that all main theorems and foundational chordal/toughness results depend
exclusively on Lean 4's three standard axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms ChordalToughness.no_minimally_tough_chordal_le_two
#print axioms ChordalToughness.no_minimally_tough_chordal_diam_le_two
#print axioms ChordalToughness.no_minimally_tough_chordal_cliqueTree_diam_le_four
#print axioms ChordalToughness.card_ge_24_of_minimally_tough_chordal_le_three

#print axioms ChordalToughness.exists_cliqueTree
#print axioms ChordalToughness.exists_two_nonadj_simplicial
#print axioms ChordalToughness.isClique_of_isMinimalSeparator
#print axioms ChordalToughness.isolated_K2_lemma
#print axioms ChordalToughness.card_W_lt_t
#print axioms ChordalToughness.outside_closed_nbr_escape
#print axioms ChordalToughness.simplicial_neighbor_obstruction
#print axioms ChordalToughness.disjoint_of_leaves
#print axioms ChordalToughness.leaf_child_master_bound
