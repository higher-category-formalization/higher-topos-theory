module

import all HigherToposTheory.Chapter7.ClassicalEtaleJointApexTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceIntervalReadback
import all HigherToposTheory.Chapter7.ClassicalEtaleNamedSourceAction

/-! The action of a restricted source interval on the original scheme components. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality SliceClassification

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (X : Scheme.{u}) [IsLocallyNoetherian X] {Y Z : KanCat.{u}}

private theorem sourceInterval_action (f : Y ⟶ Z)
    (H : SSet.Homotopy (source X Y) (source X Z))
    (h : natTransHom H = natTransHom (boundedSourceConeCoefficientHomotopy
      (topology X) (⊤_ (Site X)) f)) :
    spacesπ₀.map (coneCoefficientAtApex H) = sourceApexMap X f := by
  let J := topology X
  let x := ⊤_ (Site X)
  let : (BoundedMappingIndex J x).Quasicategory :=
    (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J x)).1
  let : (D X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let G := boundedSourceConeCoefficientHomotopy J x f
  have he := congrArg (fun φ ↦ stageValueHom φ (simplicialRightConeVertex (D X))) h
  rw [stageValueHom_homotopy, stageValueHom_homotopy] at he
  have hb : natTransHom (homotopyPrecomp (simplicialRightConeDiagram.app (D X)) G) =
      chartedSourceCoefficient J f := boundedSourceConeCoefficientHomotopy_base_class J x f
  have ha := apexComponentsMap_of_coneHomotopy (T := D X)
    (boundedSourceCone_isColimit (J := J) (X := x) Y) G
  rw [hb, chartedSourceApexMap_eq X f] at ha
  unfold coneCoefficientAtApex
  rw [he]
  exact ha.symm

private abbrev restrictedSourceIso {A : SSet.{u + 2}} (i : A ⟶ D X) (W : KanCat.{u}) :=
  spacesπ₀.mapIso (coneApexRestrictionIso i (source X W))

private theorem restrictedSource_action {A : SSet.{u + 2}} (i : A ⟶ D X)
    (f : Y ⟶ Z) (H : SSet.Homotopy (source X Y) (source X Z))
    (h : natTransHom H = natTransHom (boundedSourceConeCoefficientHomotopy
      (topology X) (⊤_ (Site X)) f)) :
    spacesπ₀.map (coneCoefficientAtApex (homotopyPrecomp (simplicialRightConeFunctor.map i) H)) ≫
        (restrictedSourceIso X i Z).hom =
      (restrictedSourceIso X i Y).hom ≫ sourceApexMap X f := by
  rw [← sourceInterval_action X f H h]
  exact (spacesπ₀.map_comp _ _).symm.trans
    ((congrArg spacesπ₀.map (coneCoefficientAtApex_restrict i H)).trans (spacesπ₀.map_comp _ _))

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
