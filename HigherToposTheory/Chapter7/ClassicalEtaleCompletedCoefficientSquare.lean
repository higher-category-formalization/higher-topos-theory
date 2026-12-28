module

import all HigherToposTheory.Chapter7.ClassicalEtaleProductCoefficientNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleStrictCoefficientCylinder
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointNaturality

/-! The coefficient square of the actual completed product comparison. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification HoyoisLocalizedComparison

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem natTransHom_transport {T V : SSet.{v}} {a b a' b' : T ⟶ V}
    (h₀ : a = a') (h₁ : b = b') (H : SSet.Homotopy a b) (H' : SSet.Homotopy a' b')
    (h : H.h = H'.h) :
    natTransHom H ≫ eqToHom (congrArg functorHomotopyObj h₁) =
      eqToHom (congrArg functorHomotopyObj h₀) ≫ natTransHom H' := by
  subst a' b'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using natTransHom_congr h

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private def strictTestPath {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    SSet.Homotopy (strictSlice J (X := X) Y) (strictSlice J (X := X) Z) :=
  let H := coefficientPathInProduct J (X := X) f
  liftedHomotopy (UL.map H.h)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₀)
    (by rw [← UL.map_comp]; exact congrArg UL.map H.h₁)

private theorem strictTestPath_comp_chart {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (homotopyPostcomp (UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u})
      (strictTestPath J (X := X) f)).h =
      (liftMappingHomotopy (chartPath J hX f)).h := by
  change ((liftedCylinderIso _).inv ≫ UL.map (coefficientCylinderInProduct J (X := X) f)) ≫
      UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u} =
    (liftedCylinderIso _).inv ≫ UL.map
      (coefficientCylinderInProduct J (X := X) f ≫ chartSource J hX) ≫ spacesValueUniverseLift.{u}
  rw [Functor.map_comp, Category.assoc, Category.assoc]

private theorem strictTestPath_comp_strict {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    (homotopyPostcomp (pairedStrictSource J hX) (strictTestPath J (X := X) f)).h =
      (literalStrictCoefficientPath J (X := X) f).h := by
  rw [literalStrictCoefficientPath_chart J hX f]
  exact Category.assoc _ _ _

private theorem completedCoefficientSquare {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let r (A : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (pairedStrictSource_slice J hX A).symm)
    let c (A : KanCat.{u}) := eqToHom (congrArg functorHomotopyObj (chartSource_slice_lift J hX A))
    natTransHom (literalStrictCoefficientPath J (X := X) f) ≫
        r Z ≫ natTransHom (pairedCompletedSlice J hX Z) =
      r Y ≫ natTransHom (pairedCompletedSlice J hX Y) ≫
        eqToHom (congrArg functorHomotopyObj (chartSource_slice_lift J hX Y).symm) ≫
        natTransHom (liftMappingHomotopy (chartPath J hX f)) ≫ c Z := by
  dsimp only
  let E := strictTestPath J (X := X) f
  let W := pairedCompletedComparison J hX
  have hr := natTransHom_transport
    (pairedStrictSource_slice J hX Y).symm (pairedStrictSource_slice J hX Z).symm
    (literalStrictCoefficientPath J (X := X) f) (homotopyPostcomp (pairedStrictSource J hX) E)
    (strictTestPath_comp_strict J hX f).symm
  have hc := natTransHom_transport (chartSource_slice_lift J hX Y) (chartSource_slice_lift J hX Z)
    (liftMappingHomotopy (chartPath J hX f)) (homotopyPostcomp _ E)
    (strictTestPath_comp_chart J hX f).symm
  have hn := natTransHom_interchange W E
  have hcz :
      natTransHom (homotopyPostcomp (UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u}) E) =
        eqToHom (congrArg functorHomotopyObj (chartSource_slice_lift J hX Y).symm) ≫
          natTransHom (liftMappingHomotopy (chartPath J hX f)) ≫
          eqToHom (congrArg functorHomotopyObj (chartSource_slice_lift J hX Z)) := by
    let cY := congrArg functorHomotopyObj (chartSource_slice_lift J hX Y)
    have h := congrArg (fun a ↦ eqToHom cY.symm ≫ a) hc
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h.symm
  let rY := eqToHom (congrArg functorHomotopyObj (pairedStrictSource_slice J hX Y).symm)
  calc
    _ = rY ≫ natTransHom (homotopyPostcomp (pairedStrictSource J hX) E) ≫
        natTransHom (pairedCompletedSlice J hX Z) := by
      simpa only [Category.assoc] using congrArg
        (· ≫ natTransHom (pairedCompletedSlice J hX Z)) hr
    _ = rY ≫ natTransHom (pairedCompletedSlice J hX Y) ≫
        natTransHom (homotopyPostcomp (UL.map (chartSource J hX) ≫ spacesValueUniverseLift.{u}) E) :=
      congrArg (rY ≫ ·) hn
    _ = _ := congrArg (fun a ↦ rY ≫ natTransHom (pairedCompletedSlice J hX Y) ≫ a) hcz

end

end HigherToposTheory.HoyoisTestSpaceNaturality
