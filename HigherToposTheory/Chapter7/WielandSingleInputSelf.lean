module

public import HigherToposTheory.Chapter7.WielandEMEvaluation
public import HigherToposTheory.Chapter7.WielandPointedMaps
public import HigherToposTheory.Chapter7.WielandSingleInputDiagonal

/-!
# Pointed self-maps of the mod-two Eilenberg–Mac Lane space

In degree `n` the diagonal distinguishes simplices, so there is at most one
simplex with nonzero diagonal. Pointedness fixes the zero simplex even for
`n = 0`.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane

/-- Every pointed simplicial self-map of `K(ℤ/2, n)` is constant or the identity. -/
theorem pointed_self (n : ℕ) (f : PMap (zeroVertex (ZMod 2) n) (zeroVertex (ZMod 2) n)) :
    f.map = SSet.const (zeroVertex (ZMod 2) n) ∨ f.map = 𝟙 _ := by
  by_cases h : ∀ x, emEval f.map x = 0
  · exact Or.inl (emEval_ext h)
  obtain ⟨y, hy⟩ := not_forall.mp h
  have hp : f.map.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) n :=
    (pointedMapEquiv _ _ f).property
  have hz : emZero (X := EM n) n ≫ f.map = emZero n := by
    rw [emZero, SSet.const_comp, hp]
  have fixes_zero (x : (EM n) _⦋n⦌) (hx : emEval (𝟙 (EM n)) x = 0) :
      emEval f.map x = 0 := by
    have he : x = (emZero n).app _ x := diagonal_injective n hx
    rw [he, ← emEval_comp, hz, emEval_emZero]
  have unique : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b := by decide
  right
  apply emEval_ext
  intro x
  by_cases hx : emEval (𝟙 (EM n)) x = 0
  · exact (fixes_zero x hx).trans hx.symm
  have he : x = y := diagonal_injective n (unique _ _ hx (mt (fixes_zero y) hy))
  subst x
  exact unique _ _ hy hx

end HigherToposTheory.WielandTower.SingleInput
