module

import all HigherToposTheory.Chapter7.ClassicalEtaleCurriedCoefficientComparison
import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceEdge

/-! Restriction of the coherent literal source classifier to the original
strict Kan coefficient interval. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 650000 in
private theorem literalBoundedMappingClassifier_strictCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    liftedStrictCoefficient f ≫ literalBoundedMappingClassifier J hX =
      coefficientInterval (homotopyPostcomp (literalBoundedMappingFamily J hX) (strictTestPath J (X := X) f)) := by
  let T := BoundedMappingIndex J X
  let V := spaces.{u}
  let L := literalBoundedMappingFamily J hX
  let j := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
  let e := SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge
  let m := Functor.LaxMonoidal.μ UL T (Δ[1] : SSet.{u + 1})
  have hj : (UL.obj T ◁ j) ≫ m = (liftedCylinderIso T).inv := by
    have hf : inv m ≫ fst _ _ = UL.map (fst T (Δ[1] : SSet.{u + 1})) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst]
    have hs : inv m ≫ snd _ _ = UL.map (snd T (Δ[1] : SSet.{u + 1})) := by
      rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
    apply (cancel_mono (inv m)).1
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hf]
      rfl
    · rw [Category.assoc, hs]
      rfl
  apply uncurry_injective
  change uncurry ((j ≫ UL.map e) ≫ curry (Functor.LaxMonoidal.μ UL T V ≫ L)) =
    uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv
      (curry (((liftedCylinderIso T).inv ≫ UL.map (T ◁ e)) ≫ L))))
  rw [Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry, uncurry_curry, whiskerLeft_comp]
  simp only [Category.assoc]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc UL T e]
  simpa only [Category.assoc] using congrArg (fun k ↦ k ≫ UL.map (T ◁ e) ≫ L) hj

end

end HigherToposTheory.HoyoisTestSpaceNaturality
