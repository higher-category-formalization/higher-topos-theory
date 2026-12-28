module

public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# The discrete coordinate of the loop unit

At the last positive upper degree, descent retains a projection that
vanishes on every pointed map from the cyclic nerve.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

example {ι : Type} (d : ι → ℕ) (t : ℕ) (i : ι) (hi : d i = t + 1) :
    let E := fun j => d j - (t + 1)
    let p := gemProjection E i
    UnitDescent d t (d i) (gemProjection (fun j => d j - t) i) p ∧
      p ≠ emZero (E i) ∧
      ∀ f : PMap b2 (gemPoint E), f.map ≫ p = emZero (E i) := by
  intro E p
  have hzero : E i = 0 := Nat.sub_eq_zero_of_le hi.le
  refine ⟨?_, ?_, ?_⟩
  · suffices ∀ (D F : ι → ℕ) (he : F = fun j => D j - 1), D i = 1 →
        RelativeDescent (.ofSimplex (gemPoint F)) (D i)
          (shiftLoopUnit D F he ▷ Δ[1] ≫ loopEval (gemPoint D) ≫ gemProjection D i)
          (gemProjection F i ≫ eqToHom (congrArg EM (congrFun he i))) from
      this (fun j => d j - t) E (unitShiftDegrees d t) (by omega)
    intro D F he hone
    subst F
    rw [shiftLoopUnit, loopUnit_eval, eqToHom_refl, Category.comp_id]
    have coord (m : ℕ) (hm : m = 1) {X : SSet.{0}} (A : X.Subcomplex)
        (g : X ⟶ EM (m - 1)) :
        RelativeDescent A m (g ▷ Δ[1] ≫ loopUnitCoordinate m) g := by
      subst m
      rw [loopUnitCoordinate, comp_loopCoboundary, Category.comp_id]
      exact RelCylinder.refl _ _
    exact coord _ hone _ _
  · -- The unpointed family of bar cocycles has value one in this coordinate.
    intro hp
    have h := congrArg (fun q => gemLift E (fun j => barCocycle2 (E j)) ≫ q) hp
    dsimp only [p] at h
    rw [gemLift_projection, comp_emZero] at h
    exact one_ne_zero (α := ZMod 2) ((evalAlt_barCocycle2 (E i)).symm.trans
      ((congrArg evalAlt h).trans rfl))
  · intro f
    have hf : evalAlt (f.map ≫ p) = 0 :=
      (cyclicClassEquiv E f.homotopyClass i).property hzero
    rw [cocycle_eq_smul_barCocycle2 (f.map ≫ p), hf, smulCocycle_zero]
    rfl

end HigherToposTheory.WielandTower
