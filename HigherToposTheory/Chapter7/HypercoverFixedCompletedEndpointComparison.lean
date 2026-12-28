module

public import HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomInvertibility
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter5.AdjointMappingSpaceDiagrams

/-!
# The coherent fixed endpoint change

Restrict one Kan universe-lift comparison to the original bounded mapping
labels. Transport from this restriction to the endpoint of the named Hom class.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison SliceClassification HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev completedRawValue := liftedSimplicialNerveMap rawKanLift.{u}
private abbrev completedLiftedValue := liftedSimplicialNerveMap kanValueUniverseLift.{u}

private def completedRawValueIso :
    functorHomotopyObj completedRawValue.{u} ≅ functorHomotopyObj completedLiftedValue.{u} := by
  have h := areHomotopic_rawKanLift_kanValueUniverseLift.{u}
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  exact h.some

/-- One comparison on the entire raised Kan chart, before restricting to any coefficient. -/
private def completedRawValueComparison :
    SSet.Homotopy completedRawValue.{u} completedLiftedValue.{u} :=
  (exists_natTransHom_eq completedRawValueIso.{u}.hom).choose

private theorem completedRawValueComparison_class :
    natTransHom completedRawValueComparison.{u} = completedRawValueIso.{u}.hom :=
  (exists_natTransHom_eq completedRawValueIso.{u}.hom).choose_spec

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev fixedCompletedKanLabel (P : Cᵒᵖ ⥤ SSet.{u}) :=
  UL.map (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P ≫ kanNerveLiftIso.inv)

private theorem fixedCompletedKanLabel_raw (P : Cᵒᵖ ⥤ SSet.{u}) :
    fixedCompletedKanLabel C J X P ≫ completedRawValue.{u} =
      UL.map (boundedCompletedHomPair C J X (𝟙 _)
        (SSet.const (completedCoefficientVertex C P))) ≫ oppositeStrictPairing C := by
  rw [fixedPairingRepresented, fixedProductLabel_eq]
  let F := (liftCompletedOpposite C).comp V (raisedRawRepresented C P)
  have h : liftedSimplicialNerveMap (raisedCompletedRepresented C P) =
      UL.map (simplicialNerveFunctor.map F) ≫ completedRawValue.{u} := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro σ
    exact (EnrichedFunctor.comp_assoc σ.down F rawKanLift).symm
  rw [h, ← UL.map_comp_assoc, raisedCompletedRepresented_base]

private theorem fixedCompletedKanLabel_lifted (P : Cᵒᵖ ⥤ SSet.{u}) :
    fixedCompletedKanLabel C J X P ≫ completedLiftedValue.{u} =
      UL.map (boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) P) ≫ spacesValueUniverseLift.{u} := by
  simp only [fixedCompletedKanLabel, completedLiftedValue, spacesValueUniverseLift,
    Functor.map_comp, Category.assoc]

/-- The fixed endpoint cylinder is the restriction of the single chart comparison. -/
private def fixedCompletedHomEndpointComparison (P : Cᵒᵖ ⥤ SSet.{u}) :=
  simplicialHomotopyOfCylinder
    ((fixedCompletedKanLabel C J X P ▷ (Δ[1] : SSet.{u + 2})) ≫
      completedRawValueComparison.{u}.h)
    ((homotopyPrecomp (fixedCompletedKanLabel C J X P) completedRawValueComparison.{u}).h₀.trans
      (fixedCompletedKanLabel_raw C J X P))
    ((homotopyPrecomp (fixedCompletedKanLabel C J X P) completedRawValueComparison.{u}).h₁.trans
      (fixedCompletedKanLabel_lifted C J X P))

private theorem fixedCompletedHomEndpointComparison_class (P : Cᵒᵖ ⥤ SSet.{u}) :
    natTransHom (fixedCompletedHomEndpointComparison C J X P) =
      natTransWhiskerLeft (fixedCompletedKanLabel C J X P)
        (fixedCompletedKanLabel_raw C J X P) (fixedCompletedKanLabel_lifted C J X P)
        completedRawValueIso.{u}.hom := by
  rw [← completedRawValueComparison_class]
  exact (natTransWhiskerLeft_natTransHom _ _ _ _ _ rfl).symm

/-- A fixed endpoint isomorphism obtained by restricting the whole chart. -/
private def fixedCompletedHomEndpointIso (P : Cᵒᵖ ⥤ SSet.{u}) :=
  letI : IsIso (natTransHom (fixedCompletedHomEndpointComparison C J X P)) := by
    rw [fixedCompletedHomEndpointComparison_class]
    unfold natTransWhiskerLeft
    infer_instance
  asIso (natTransHom (fixedCompletedHomEndpointComparison C J X P))

private def fixedEndpointChoiceChange (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (fixedCompletedHomEndpointIso C J X P).symm ≪≫
    (fixedCompletedHomStrictEndpoint C J X P).some

private def fixedEndpointChoiceChangeLiftedCylinder (P : Cᵒᵖ ⥤ SSet.{u}) :=
  (exists_natTransHom_eq (fixedEndpointChoiceChange C J X P).hom).choose

private def fixedEndpointChoiceChangeCylinder (P : Cᵒᵖ ⥤ SSet.{u}) :=
  lowerMappingTransformation (fixedEndpointChoiceChangeLiftedCylinder C J X P)

private theorem fixedEndpointChoiceChangeCylinder_lift (P : Cᵒᵖ ⥤ SSet.{u}) :
    natTransHom (liftMappingHomotopy (fixedEndpointChoiceChangeCylinder C J X P)) =
      (fixedEndpointChoiceChange C J X P).hom :=
  (liftMapping_lowerMapping (fixedEndpointChoiceChangeLiftedCylinder C J X P)).trans
    (exists_natTransHom_eq (fixedEndpointChoiceChange C J X P).hom).choose_spec

/-- Change from the shared endpoint comparison to the endpoint of the named fixed Hom map. -/
public def fixedEndpointChoiceChangeIso (P : Cᵒᵖ ⥤ SSet.{u}) :=
  let H := fixedEndpointChoiceChangeLiftedCylinder C J X P
  letI : IsIso (natTransHom H) := by
    rw [show natTransHom H = (fixedEndpointChoiceChange C J X P).hom from
      (exists_natTransHom_eq (fixedEndpointChoiceChange C J X P).hom).choose_spec]
    infer_instance
  letI : IsIso (natTransHom (fixedEndpointChoiceChangeCylinder C J X P)) :=
    (natTransHom_isIso_iff _).2 (lowerMappingTransformation_isIso H ((natTransHom_isIso_iff H).1 inferInstance))
  asIso (natTransHom (fixedEndpointChoiceChangeCylinder C J X P))


end
end HigherToposTheory.HoyoisTestSpaceNaturality
