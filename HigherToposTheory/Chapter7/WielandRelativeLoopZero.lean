module

public import HigherToposTheory.Chapter7.WielandLoopPullback
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Coboundary loops relative to a subcomplex

For the double suspension in the Wieland tower (HTT Warning 7.2.2.31), the
second loop must stay zero over every fixed side of the first cylinder.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {X : SSet.{0}} {m : ℕ}

/-- A relative cocycle gives a loop vanishing on both ends and over all of `A`. -/
theorem relativeSides_loopCoboundary_zero (A : X.Subcomplex) (c : X ⟶ EM m)
    (hc : A.ι ≫ c = emZero m) :
    (relativeSides A).ι ≫ loopCoboundary c = emZero (m + 1) := by
  rw [← comp_emZero (relativeSides A).ι, relativeSides_eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [loopCoboundary, ι₀_coPath_assoc, coZero_comp_coboundary, comp_emZero]
  · rw [loopCoboundary, ι₁_coPath_assoc, Category.assoc, cocycles_ι_coboundary,
      comp_emZero, comp_emZero]
  · rw [comp_loopCoboundary, hc, loopCoboundary_emZero, comp_emZero]

/-- The final endpoint of a stationary cochain path detects vanishing on `A`. -/
theorem emZero_of_coPath_stationary (A : X.Subcomplex) (c : X ⟶ EM m)
    (h : A.ι ▷ Δ[1] ≫ coPath (c ≫ (cocycles (ZMod 2) m).ι) = coZero m) :
    A.ι ≫ c = emZero m := by
  rw [coPath_naturality] at h
  have he := congrArg (ι₁ ≫ ·) h
  rw [ι₁_coPath, ← Category.assoc] at he
  exact (cancel_mono (cocycles (ZMod 2) m).ι).mp he

end HigherToposTheory.WielandTower
