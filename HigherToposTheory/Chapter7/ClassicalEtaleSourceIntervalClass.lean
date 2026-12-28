module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceInterval
import all HigherToposTheory.Chapter7.ProOpenNestedCocones

/-! Read the coefficient interval of the original source cone in the homotopy
category of cones using faithful restriction to the actual bounded diagram. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison HoyoisEquivalenceRecognition SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

set_option maxHeartbeats 850000 in
private theorem boundedSourceInterval_class {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (H : SSet.Homotopy (boundedSourceCone J X Y) (boundedSourceCone J X Z))
    (h : let T := UL.obj (BoundedMappingIndex J X)
      let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app spaces.{u + 1}
      coefficientInterval H ≫ p = liftedStrictCoefficient f ≫ literalBoundedMappingClassifier J hX) :
    natTransHom H = natTransHom (boundedSourceConeCoefficientHomotopy J X f) := by
  let T := UL.obj (BoundedMappingIndex J X)
  let i := simplicialRightConeDiagram.app T
  let E := homotopyPostcomp (literalBoundedMappingFamily J hX) (strictTestPath J (X := X) f)
  let F : SSet.Homotopy (colimitConeDiagram (boundedSourceCone J X Y))
      (colimitConeDiagram (boundedSourceCone J X Z)) := homotopyPrecomp i H
  let G := boundedSourceConeCoefficientHomotopy J X f
  let hC (W : KanCat.{u}) :=
    (literalBoundedMappingFamily_fixed J hX W).trans (boundedSourceBase_slice J X W)
  have he : coefficientInterval F = coefficientInterval E :=
    (coefficientInterval_pre i H).symm.trans
      (h.trans (literalBoundedMappingClassifier_strictCoefficient J hX f))
  have he' : F.h = E.h := by
    have hu := congrArg uncurry he
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry F.h))) =
      uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry E.h))) at hu
    rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry_curry, uncurry_curry] at hu
  have hE := natTransHom_transport (hC Y) (hC Z) E F he'.symm
  have hr := literalBoundedMappingFamily_edge J hX f
  let B (W : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (literalBoundedMappingFamily_fixed J hX W))
  let C' (W : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (boundedSourceBase_slice J X W))
  let O := natTransHom (liftMappingHomotopy (boundedOriginalCoefficient C J X (constantCoefficientDiagram C f)))
  have hcomp (W : KanCat.{u}) : eqToHom (congrArg functorHomotopyObj (hC W)) = B W ≫ C' W := by
    dsimp only [B, C']
    rw [← eqToHom_trans]
  have hEA : natTransHom E ≫ B Z ≫ C' Z = B Y ≫ C' Y ≫ natTransHom F := by
    simpa only [hcomp, Category.assoc] using hE
  have hOB : natTransHom E ≫ B Z ≫ C' Z = B Y ≫ O ≫ C' Z := by
    simpa only [Category.assoc] using congrArg (· ≫ C' Z) hr
  have : IsIso (B Y) := inferInstanceAs (IsIso (eqToHom _))
  have hFO : C' Y ≫ natTransHom F = O ≫ C' Z := (cancel_epi (B Y)).1 (hEA.symm.trans hOB)
  have hF : natTransHom F = chartedSourceCoefficient J (X := X) f := by
    have hh := congrArg (eqToHom (congrArg functorHomotopyObj (boundedSourceBase_slice J X Y).symm) ≫ ·) hFO
    simpa only [chartedSourceCoefficient, Category.assoc, C', O, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp] using hh
  have hG : natTransHom (homotopyPrecomp i G) = chartedSourceCoefficient J (X := X) f :=
    boundedSourceConeCoefficientHomotopy_base_class J X f
  let : FunctorToTypes.Small.{u + 1} T :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  let : (BoundedMappingIndex J X).Quasicategory := (quasicategory_ulift_iff _).2
    (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J X)).1
  let : T.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply colimitPrismHom_faithful_restriction (J := T)
    (boundedSourceCone_isColimit Y) (boundedSourceCone_isColimit Z)
  exact (natTransWhiskerLeft_natTransHom i rfl rfl H F rfl).trans
    (hF.trans (hG.symm.trans (natTransWhiskerLeft_natTransHom i rfl rfl G (homotopyPrecomp i G) rfl).symm))

end

end HigherToposTheory.HoyoisTestSpaceNaturality
