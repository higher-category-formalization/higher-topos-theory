module

import HigherToposTheory.Chapter1.IntervalEndomorphisms

/-! Actual vertex restrictions characterize an arbitrary interval endomorphism.
This exercises the classified map, not merely pairwise distinctness of the
already-known three cases. -/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace B49Regression

/-- The original two vertex restrictions are different exactly for the identity. -/
theorem distinctVertices_iff_id (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) :
    ((SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g ≠
       SSet.stdSimplex.δ 1 ≫ g) ↔ g = 𝟙 _ := by
  constructor
  · intro h
    rcases stdSimplex_one_edge_eq_id_or_const g with h' | ⟨i, rfl⟩
    · exact h'
    · exact False.elim (h (by simp only [SSet.comp_const]))
  · rintro rfl
    simpa only [Category.comp_id] using stdSimplex_δ_zero_ne_δ_one.{u}

/-- If both original vertex restrictions pick a specified vertex, the
entire map is the constant map at that vertex. In particular, the two
possible constant values cannot be conflated. -/
theorem constantAtSpecifiedVertex (g : (Δ[1] : SSet.{u}) ⟶ Δ[1]) (j : Fin 2)
    (h0 : (SSet.stdSimplex.δ 0 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm j))
    (h1 : (SSet.stdSimplex.δ 1 : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ g =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) :
    g = SSet.const (SSet.stdSimplex.obj₀Equiv.symm j) := by
  rcases stdSimplex_one_edge_eq_id_or_const g with rfl | ⟨i, rfl⟩
  · exfalso
    apply stdSimplex_δ_zero_ne_δ_one.{u}
    simpa only [Category.comp_id] using (h0.trans h1.symm)
  · rw [SSet.comp_const] at h0
    have hij := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
      SSet.stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) h0
    have : i = j := by
      simpa only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using hij
    subst i
    rfl

end B49Regression
