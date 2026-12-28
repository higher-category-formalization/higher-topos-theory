module

public import HigherToposTheory.Chapter7.WielandCochainInterpolate
public import HigherToposTheory.Chapter7.WielandCochainSumBoundary
public import HigherToposTheory.Chapter7.WielandLoopCoboundary
public import HigherToposTheory.Chapter7.WielandRelativeSides

/-!
# Addition of relative coboundary loops

The path to a sum and the sum of the chosen paths agree on both ends and
over the fixed subcomplex. Interpolating between them keeps these sides fixed.
-/

@[expose] public noncomputable section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Looping a sum agrees with adding the loops up to homotopy relative to
both ends and the entire cylinder over `A`. -/
theorem relative_loopCoboundary_add {X : SSet.{0}} {m : ℕ} (A : X.Subcomplex)
    (a b : X ⟶ EM m) (ha : A.ι ≫ a = emZero m) (hb : A.ι ≫ b = emZero m) :
    RelCylinder (relativeSides A) (loopCoboundary (emAdd a b))
      (emAdd (loopCoboundary a) (loopCoboundary b)) := by
  unfold loopCoboundary
  rw [← coSum_coboundary]
  apply RelCylinder.postcomp
  apply relCylinder_cochains
  refine (relativeSides_eq_iff A _ _).2 ⟨?_, ?_, ?_⟩
  · rw [comp_coSum, ι₀_coPath, ι₀_coPath, ι₀_coPath, coSum_self]
  · rw [comp_coSum, ι₁_coPath, ι₁_coPath, ι₁_coPath, coSum_cocycles]
  · have stationary (c : X ⟶ EM m) (hc : A.ι ≫ c = emZero m) :=
      coPath_stationary A.ι (c ≫ (cocycles (ZMod 2) m).ι) (by
        rw [← Category.assoc, hc]
        rfl)
    rw [comp_coSum, stationary a ha, stationary b hb, coSum_self,
      stationary (emAdd a b) (by rw [comp_emAdd, ha, hb, emAdd_self])]

end HigherToposTheory.WielandTower
