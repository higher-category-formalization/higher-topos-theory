module

import all HigherToposTheory.Chapter7.ClassicalEtaleSourceCoefficientApex
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient

/-! The bounded restriction carries the original full source coefficient map. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisTestSpaceNaturality HoyoisEquivalenceRecognition
  HoyoisLocalizedComparison HoyoisDegreeZero SliceClassification

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable (X : Scheme.{u})

private theorem chartedSourceApexMap_full {Y Z : KanCat.{u}} (f : Y ⟶ Z) :
    let J := topology X
    let A := HypercoverIndex.ObjectClass.split J (⊤_ (Site X))
    letI : (BoundedMappingIndex J (⊤_ (Site X))).Quasicategory :=
      (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
    letI : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    apexComponentsMap (T := D X) (boundedSourceCone_isColimit
      (J := J) (X := ⊤_ (Site X)) Y) (chartedSourceCoefficient J f) ≫ (sourceApexIso X Z).hom =
      (sourceApexIso X Y).hom ≫ spacesπ₀.map (fullSourceApexCoefficient J (⊤_ (Site X)) f) := by
  dsimp only
  let J := topology X
  let x := ⊤_ (Site X)
  let A := HypercoverIndex.ObjectClass.split J x
  let : (BoundedMappingIndex J x).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered A).1
  let : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let H := boundedSourceConeCoefficientHomotopy J x f
  let L := sourceConeCoefficientHomotopy J x f
  let i := simplicialRightConeFunctor.map (boundedSourceInclusion J x)
  let v := simplicialRightConeVertex (D X)
  let w := simplicialRightConeVertex (largeComparisonIndex J x)
  have hv : i.app (op ⦋0⦌) v = w := simplicialRightConeVertex_map _
  have hb := boundedSourceConeCoefficientHomotopy_base_class J x f
  change natTransHom (homotopyPrecomp (simplicialRightConeDiagram.app (D X)) H) =
    chartedSourceCoefficient J f at hb
  have hh := apexComponentsMap_of_coneHomotopy (T := D X)
    (boundedSourceCone_isColimit (J := J) (X := x) Y) H
  rw [hb] at hh
  rw [hh]
  have hV (K : KanCat.{u}) :
      (boundedSourceCone J x K).app (op ⦋0⦌) v = (sourceCone K).app (op ⦋0⦌) w :=
    congrArg ((sourceCone (J := J) (X := x) K).app (op ⦋0⦌) ·) hv
  have he : (homEdge H v).edge = (homEdge L w).edge := by
    change (homEdge (homotopyPrecomp i L) v).edge = _
    rw [homEdge_homotopyPrecomp]
    exact congrArg (fun k ↦ (homEdge L k).edge) hv
  have hclass := eqToHom_homMk_eqToHom _ _ he (congrArg HomotopyCategory.mk (hV Y).symm)
    (congrArg HomotopyCategory.mk (hV Z))
  have hclass' := congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk (hV Y)) ≫
    m ≫ eqToHom (congrArg HomotopyCategory.mk (hV Z).symm)) hclass
  have hclass'' : homMk (homEdge H v) =
      eqToHom (congrArg HomotopyCategory.mk (hV Y)) ≫ homMk (homEdge L w) ≫
        eqToHom (congrArg HomotopyCategory.mk (hV Z).symm) := by
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] using hclass'
  let c (K : KanCat.{u}) := congrArg HomotopyCategory.mk
    (boundedSourceCone_apex (J := J) (X := x) K)
  have ha : (apexCast (boundedSourceCone J x Y) ≫ homMk (homEdge H v) ≫
      inv (apexCast (boundedSourceCone J x Z))) ≫ eqToHom (c Z) =
      eqToHom (c Y) ≫ fullSourceApexCoefficient J x f := by
    rw [hclass'']
    change _ = eqToHom (c Y) ≫
      (eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J x Y)) ≫
        homMk (homEdge L w) ≫ eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J x Z).symm))
    simp only [apexCast, inv_eqToHom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have hp := congrArg spacesπ₀.map ha
  rw [Functor.map_comp spacesπ₀ _ (eqToHom (c Z)),
    Functor.map_comp spacesπ₀ (eqToHom (c Y)) _, eqToHom_map, eqToHom_map] at hp
  exact hp

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
