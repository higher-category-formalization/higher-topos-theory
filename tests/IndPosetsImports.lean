module

import HigherToposTheory

/-! Public root import tests for `HigherToposTheory.Chapter5.PosetNerveCompactObjects` and
`HigherToposTheory.Chapter5.IndPosets`. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Cardinal

example : List Lean.Name :=
  [``posetNerveEval_le_of_nonempty_edge,
    ``IsKappaCompactObject.exists_le_posetNerveEval,
    ``IsKappaCompactObject.exists_le_of_isLUB,
    ``HasSmallKappaFilteredColimits.exists_isLUB_range,
    ``IsKappaAccessibleQuasicategory.exists_diagram_isLUB,
    ``KappaIdeal.le_iff,
    ``KappaIdeal.mem_of_le,
    ``KappaIdeal.exists_upperBound,
    ``KappaIdeal.isLUB_sUnion,
    ``KappaIdeal.mem_iff_of_isLUB,
    ``IsKappaFiltered.exists_upperBound_range_posetNerveEval,
    ``exists_categoricalEquivalences_indObjects_nerve_kappaIdeal]

/-- The set of all natural numbers is not a compact object of the nerve of the poset `Set ℕ`: it is
the union of the finite sets `{0, …, n}`. -/
example : ¬ IsKappaCompactObject.{0, 0, 0} (C := nerve (Set ℕ)) ℵ₀ (nerveEquiv.symm Set.univ) := by
  intro h
  have hJ (S : Set ℕ) (hS : HasCardinalLT S ℵ₀) : ∃ b, ∀ j ∈ S, j ≤ b := by
    have : Finite S := (hasCardinalLT_aleph0_iff S).1 hS
    exact S.toFinite.bddAbove
  obtain ⟨n, hn⟩ := h.exists_le_of_isLUB hJ ⟨Set.Iic, fun _ _ ↦ Set.Iic_subset_Iic.2⟩
    (b := Set.univ) ⟨fun _ _ ↦ Set.subset_univ _, fun s hs n _ ↦ hs ⟨n, rfl⟩ (le_refl n)⟩ le_rfl
  exact absurd (hn (Set.mem_univ (n + 1))) (Nat.not_succ_le_self n)

/-- An `ℵ₀`-ideal is nonempty, so a point has exactly one. -/
example (I : KappaIdeal PUnit.{1} ℵ₀) : PUnit.unit ∈ I := by
  obtain ⟨b, hb, _⟩ := I.exists_upperBound (S := ∅) (Set.empty_subset _)
    (hasCardinalLT_of_finite _ _ le_rfl)
  exact hb
