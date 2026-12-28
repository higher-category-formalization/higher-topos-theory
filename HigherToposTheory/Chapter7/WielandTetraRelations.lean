module

public import HigherToposTheory.Chapter7.WielandTetraBoundary
public import HigherToposTheory.Chapter7.WielandTetraDegenerate
public import HigherToposTheory.Chapter7.WielandTetraExt
public import HigherToposTheory.Chapter7.WielandTetraTables

/-!
# Relations among tetrahedron evaluations

For the degree-three suspension test in HTT Warning 7.2.2.31, the boundaries
of three four-simplices leave only one possible independent evaluation.
-/

@[expose] public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower

/-- The outer pair and the full pattern each occur after two pairs of equal faces. -/
theorem tetra_outer_zero (f : EM 2 ⟶ EM 3) (x : (EM 2) _⦋3⦌)
    (h : tetraBits x = ![1, 0, 0, 1] ∨ tetraBits x = ![1, 1, 1, 1]) :
    emEval f x = 0 := by
  obtain ⟨y, h03, h12, h4⟩ : ∃ y : (EM 2) _⦋4⦌,
      tetraFace y 0 = tetraFace y 3 ∧ tetraFace y 1 = tetraFace y 2 ∧ tetraFace y 4 = x := by
    rcases h with h | h
    · obtain ⟨y, hy⟩ := tetra_table_outer
      exact ⟨y, tetra_ext ((hy 0).trans (hy 3).symm), tetra_ext ((hy 1).trans (hy 2).symm),
        tetra_ext ((hy 4).trans h.symm)⟩
    · obtain ⟨y, hy⟩ := tetra_table_full
      exact ⟨y, tetra_ext ((hy 0).trans (hy 3).symm), tetra_ext ((hy 1).trans (hy 2).symm),
        tetra_ext ((hy 4).trans h.symm)⟩
  have hb := tetra_boundary f y
  rwa [h03, h12, h4, CharTwo.add_cancel_right, CharTwo.add_self_eq_zero, zero_add] at hb

/-- The two alternating tetrahedra have the same value on every three-cocycle. -/
theorem tetra_alt_eq (f : EM 2 ⟶ EM 3) (x y : (EM 2) _⦋3⦌)
    (hx : tetraBits x = ![1, 0, 1, 0]) (hy : tetraBits y = ![0, 1, 0, 1]) :
    emEval f x = emEval f y := by
  obtain ⟨z, hz⟩ := tetra_table_alt
  have hb := tetra_boundary f z
  rw [tetra_outer_zero f _ (.inl (hz 0)), tetra_ext ((hz 1).trans hx.symm),
    tetra_degenerate f _ (.inl (hz 2)), tetra_ext ((hz 3).trans hy.symm),
    tetra_outer_zero f _ (.inl (hz 4)), zero_add, add_zero, add_zero] at hb
  exact CharTwo.add_eq_zero.mp hb

end HigherToposTheory.WielandTower
