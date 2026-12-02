import FormalConjectures.ErdosProblems.«1033»

/-! The 23-vertex counterexample of @LordMike, using the symmetric closure of its edge relation. -/

theorem OMA.solution : type_of% @Erdos1033.erdos_1033.variants.three_halves := by
  intro h
  obtain ⟨t, ht, hs⟩ := h 23 (SimpleGraph.fromRel fun u v : Fin 23 =>
    u < 9 ∧ 9 ≤ v ∨ 9 ≤ u ∧ u.val + 7 = v.val) (by decide +kernel)
  obtain ⟨a, b, c, _, _, _, rfl⟩ := Finset.card_eq_three.1 ht.2
  revert a b c
  decide +kernel
