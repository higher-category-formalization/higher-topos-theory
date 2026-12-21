module

public import LeanFormalizations.Quasicategories.FixedSourceArrows

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

/-- Extend a source-fixed cylinder over a left-anodyne map, with the entire
target prescribed. The target can include evaluation of a varying family. -/
theorem extendFixedSourceCylinder {A B X : SSet.{u}} [X.Quasicategory]
    {i : A ⟶ B} (hi : leftAnodyneExtensions i)
    (x : X _⦋0⦌) (a : (Δ[1] : SSet.{u}) ⊗ A ⟶ X) (b : B ⟶ X)
    (ha : leftCylinderEndpoint 0 A ≫ a = SSet.const x)
    (hb : leftCylinderEndpoint 1 A ≫ a = i ≫ b) :
    ∃ v : (Δ[1] : SSet.{u}) ⊗ B ⟶ X,
      leftCylinderEndpoint 0 B ≫ v = SSet.const x ∧
      leftCylinderEndpoint 1 B ≫ v = b ∧ ((Δ[1] : SSet.{u}) ◁ i) ≫ v = a := by
  let p : fixedSourceArrows x ⟶ X := fixedSourceArrowsTarget x
  have hp : leftFibrations p := leftFibrations_fixedSourceArrowsTarget x
  let a' : A ⟶ fixedSourceArrows x := (fixedSourceArrowsHomEquiv x).symm ⟨a, ha⟩
  have hval : (fixedSourceArrowsHomEquiv x a').val = a := by
    dsimp only [a']
    rw [Equiv.apply_symm_apply]
  have hsq : a' ≫ p = i ≫ b :=
    (fixedSourceArrowsHomEquiv_target x a').symm.trans
      ((congrArg (leftCylinderEndpoint 1 A ≫ ·) hval).trans hb)
  let sq : CommSq a' i p b := ⟨hsq⟩
  have hL : HasLiftingProperty i p := hi p hp
  obtain ⟨L⟩ := (hL.sq_hasLift sq).exists_lift
  let W := fixedSourceArrowsHomEquiv x L.l
  refine ⟨W.val, W.property, (fixedSourceArrowsHomEquiv_target x L.l).trans L.fac_right, ?_⟩
  exact (fixedSourceArrowsHomEquiv_naturality x i L.l).symm.trans
    ((congrArg (fun k : A ⟶ fixedSourceArrows x ↦ (fixedSourceArrowsHomEquiv x k).val)
      L.fac_left).trans hval)

end HigherToposTheory.AdjointFunctorCategories
