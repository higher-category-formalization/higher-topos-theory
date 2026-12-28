module

import all HigherToposTheory.Chapter7.ClassicalEtaleProductCoefficientNaturality
import all HigherToposTheory.Chapter7.HypercoverCoherentFixedCoefficientSquare

/-! The native coefficient squares in the universe of the original cones. -/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality SliceClassification Limits

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem liftMapping_square {T : SSet.{u + 1}} {p q r s : T ⟶ spaces.{u}}
    {a : SSet.Homotopy p q} {b : SSet.Homotopy q s}
    {c : SSet.Homotopy p r} {d : SSet.Homotopy r s}
    (h : natTransHom a ≫ natTransHom b = natTransHom c ≫ natTransHom d) :
    natTransHom (liftMappingHomotopy a) ≫ natTransHom (liftMappingHomotopy b) =
      natTransHom (liftMappingHomotopy c) ≫ natTransHom (liftMappingHomotopy d) := by
  let F := homotopyCategoryULiftUp.{u + 2} ((ihom T).obj spaces.{u}) ⋙
    mapHomotopyCategory (liftedFunctorMap T)
  have hh := congrArg F.map h
  simp only [Functor.map_comp] at hh
  change (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans a) ≫
      (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans b) =
    (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans c) ≫
      (mapHomotopyCategory (liftedFunctorMap T)).map (liftedNatTrans d) at hh
  rw [map_liftedNatTrans, map_liftedNatTrans, map_liftedNatTrans, map_liftedNatTrans] at hh
  apply (cancel_epi (eqToHom (liftedFunctorMap_obj p))).1
  apply (cancel_mono (eqToHom (liftedFunctorMap_obj s).symm)).1
  simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hh

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X)

private theorem liftedEvaluatedToIntrinsicSlice_naturality {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    natTransHom (liftMappingHomotopy (evaluatedPath J (X := X) f)) ≫
        natTransHom (liftMappingHomotopy (evaluatedToIntrinsicSlice J (X := X) Z)) =
      natTransHom (liftMappingHomotopy (evaluatedToIntrinsicSlice J (X := X) Y)) ≫
        natTransHom (liftMappingHomotopy (intrinsicPath J (X := X) f)) :=
  liftMapping_square (evaluatedToIntrinsicSlice_naturality J f)

private theorem liftedIntrinsicToChartSlice_naturality {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    natTransHom (liftMappingHomotopy (intrinsicPath J (X := X) f)) ≫
        natTransHom (liftMappingHomotopy (intrinsicToChartSlice J hX Z)) =
      natTransHom (liftMappingHomotopy (intrinsicToChartSlice J hX Y)) ≫
        natTransHom (liftMappingHomotopy (chartPath J hX f)) :=
  liftMapping_square (intrinsicToChartSlice_naturality J hX f)

end

end HigherToposTheory.HoyoisTestSpaceNaturality
