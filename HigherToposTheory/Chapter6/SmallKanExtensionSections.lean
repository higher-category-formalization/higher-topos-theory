module

public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter6.GroupoidObjects

import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter5.PrintedYonedaLimits

/-!
# Kan extensions along full inclusions as adjoints of the restriction

Let `B` be a small quasicategory and `P` a property of its objects. For a target with small colimits
the restriction of functors to the full subcategory of the objects with the property `P` has a left
adjoint, given by pointwise left Kan extension; for a target with small limits it has a right
adjoint, given by pointwise right Kan extension. Both adjoints are strict sections of the
restriction. For a countable `B` this is part of the construction of the coskeleton,
[HTT 6.5.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693), April 2017; the general
statement is [HTT Proposition 4.3.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open PointwiseKanExtension SimplicialCoskeleton CoveringSievePlus
open FullInclusionKanExtension (terminalSectionSpaceIso terminalSectionSpaceIso_restriction)

/-- **Left Kan extension along a full inclusion.** Let `B` be a small quasicategory, `P` a property
of its objects, and `D` a quasicategory with small colimits. The restriction of functors `B ⟶ D` to
the full subcategory of the objects with the property `P` has a left adjoint `L`, which is a section
of the restriction, and whose values are pointwise left Kan extensions. -/
theorem exists_leftKanSection {B D : SSet.{u + 1}} [B.Quasicategory] [D.Quasicategory]
    [FunctorToTypes.Small.{u} B] (P : ObjectProperty B.HomotopyCategory)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} D) :
    let A := (fullSubcategory B P : SSet.{u + 1})
    let i := (fullSubcategory B P).ι
    let r := (pre i).app D
    ∃ L : (ihom A).obj D ⟶ (ihom B).obj D,
      IsQuasicategoryLeftAdjoint L r ∧ L ≫ r = 𝟙 _ ∧
      ∀ v : ((ihom A).obj D) _⦋0⦌,
        let F := (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) v)
        IsPointwiseRelativeLeftKanExtension P (i ≫ F) (terminal.from D) (terminal.from B) F := by
  let A := (fullSubcategory B P : SSet.{u + 1})
  let i := (fullSubcategory B P).ι
  let r := (pre i).app D
  let p := terminal.from D
  let G := terminal.from B
  let T := (⊤_ SSet.{u + 1})
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  let : InnerFibration p := (quasicategory_iff_innerFibration D).1 inferInstance
  have hp := (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  obtain ⟨s, hAdj, hs, hImage⟩ := exists_pointwiseKanExtensionSection_leftAdjoint P p G hp
    (SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits P hD)
  let eA := terminalSectionSpaceIso (D := D) (i ≫ G)
  let eB := terminalSectionSpaceIso (D := D) G
  let R := sectionSpaceRestriction i p G
  let L := eA.inv ≫ s ≫ eB.hom
  let : A.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P
  let : ((ihom A).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom A D
  let : ((ihom B).obj D).Quasicategory := HigherToposTheory.quasicategory_ihom B D
  have hRestriction : R ≫ eA.hom = eB.hom ≫ r :=
    terminalSectionSpaceIso_restriction i G
  have hComparison : eB.inv ≫ R = r ≫ eA.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, hRestriction, Iso.inv_hom_id_assoc]
  refine ⟨L, hAdj.of_endpointIso eA.symm eB.symm (by simp [L]) hComparison, ?_, ?_⟩
  · change (eA.inv ≫ s ≫ eB.hom) ≫ r = 𝟙 _
    simp only [Category.assoc, ← hRestriction]
    rw [← Category.assoc s R, hs, Category.id_comp, Iso.inv_hom_id]
  · intro v
    let w := eA.inv.app (op ⦋0⦌) v
    let z := s.app (op ⦋0⦌) w
    have hZ : (mapHomotopyCategory s).essImage (HomotopyCategory.mk z) := by
      refine ⟨HomotopyCategory.mk w, ?_⟩
      rw [mapHomotopyCategory_obj_mk]
      exact ⟨Iso.refl _⟩
    rw [hImage] at hZ
    have hv := strictSectionVertex_projection p G z
    change functionSpaceVertexEquiv B D (strictSectionVertexEquiv p G z).val =
      eB.hom.app (op ⦋0⦌) z at hv
    have hF : (strictSectionVertexEquiv p G z).val =
        (functionSpaceVertexEquiv B D).symm (L.app (op ⦋0⦌) v) := by
      apply (functionSpaceVertexEquiv B D).injective
      rw [hv, Equiv.apply_symm_apply]
      rfl
    change IsPointwiseRelativeLeftKanExtension P (i ≫ (strictSectionVertexEquiv p G z).val)
      p G (strictSectionVertexEquiv p G z).val at hZ
    rwa [hF] at hZ

set_option backward.isDefEq.respectTransparency false in
/-- **Right Kan extension along a full inclusion.** Let `B` be a small quasicategory, `P` a property
of its objects, and `X` a quasicategory with small limits (expressed as small colimits in the
opposite quasicategory). The restriction of functors `B ⟶ X` to the full subcategory of the objects
with the property `P` has a right adjoint `R`, which is a section of the restriction, and whose
values are pointwise right Kan extensions. -/
theorem exists_rightKanSection {B X : SSet.{u + 1}} [B.Quasicategory] [X.Quasicategory]
    [FunctorToTypes.Small.{u} B] (P : ObjectProperty B.HomotopyCategory)
    (hX : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} X.op) :
    let A := (fullSubcategory B P : SSet.{u + 1})
    let i := (fullSubcategory B P).ι
    let r := (pre i).app X
    ∃ R : (ihom A).obj X ⟶ (ihom B).obj X,
      IsQuasicategoryLeftAdjoint r R ∧ R ≫ r = 𝟙 _ ∧
      ∀ (v : ((ihom A).obj X) _⦋0⦌) (x : B _⦋0⦌),
        IsLimitDiagram (inducedRightCommaCone P
          ((functionSpaceVertexEquiv B X).symm (R.app (op ⦋0⦌) v)) x) := by
  let : FunctorToTypes.Small.{u} B.op := small_op B
  let A := (fullSubcategory B P : SSet.{u + 1})
  let i := (fullSubcategory B P).ι
  let r := (pre i).app X
  let P' := oppositeObjectProperty P
  let A' := (fullSubcategory B.op P' : SSet.{u + 1})
  let i' := (fullSubcategory B.op P').ι
  let r' := (pre i').app X.op
  let : B.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : A.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P
  let : A'.Quasicategory := HigherToposTheory.fullSubcategory_quasicategory P'
  let : ((ihom A).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom A X
  let : ((ihom B).obj X).Quasicategory := HigherToposTheory.quasicategory_ihom B X
  let : ((ihom A).obj X).op.Quasicategory := quasicategory_op
  let : ((ihom B).obj X).op.Quasicategory := quasicategory_op
  let : opFunctor.{u + 1}.IsEquivalence := opEquivalence.isEquivalence_functor
  obtain ⟨L, hAdj, hSection, hPointwise⟩ :=
    exists_leftKanSection P' hX
  let e := fullSubcategoryOppositeIso P
  let eA := functorOppositeIso A X ≪≫ AugmentedParallelPair.preIso e.symm X.op
  let eB := functorOppositeIso B X
  have hRestriction : eB.hom ≫ r' = opFunctor.map r ≫ eA.hom := by
    change eB.hom ≫ r' = opFunctor.map r ≫
      (functorOppositeIso A X).hom ≫ (pre e.inv).app X.op
    rw [← Category.assoc, ← functorOppositeIso_pre i X, Category.assoc, ← NatTrans.comp_app,
      ← pre_map, ← fullSubcategoryOppositeIso_hom_ι P, Iso.inv_hom_id_assoc]
  let Rop := eA.hom ≫ L ≫ eB.inv
  let R := opFunctor.preimage Rop
  have hR : opFunctor.map R = Rop := Functor.map_preimage _ _
  have hOpp : IsQuasicategoryLeftAdjoint (opFunctor.map R) (opFunctor.map r) := by
    apply hAdj.of_endpointIso eA eB _ hRestriction
    rw [hR]
    simp [Rop]
  refine ⟨R, isQuasicategoryLeftAdjoint_of_op hOpp, ?_, ?_⟩
  · apply opFunctor.map_injective
    rw [CategoryTheory.Functor.map_comp opFunctor, CategoryTheory.Functor.map_id opFunctor, hR]
    change (eA.hom ≫ L ≫ eB.inv) ≫ opFunctor.map r = 𝟙 _
    have h : eB.inv ≫ opFunctor.map r = r' ≫ eA.inv := by
      rw [Iso.eq_comp_inv, Category.assoc, ← hRestriction, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, h, ← Category.assoc L, hSection,
      Category.id_comp, Iso.hom_inv_id]
  · intro v x
    let w := eA.hom.app (op ⦋0⦌) (opObjEquiv.symm v)
    let F := (functionSpaceVertexEquiv B X).symm (R.app (op ⦋0⦌) v)
    have hVertex : functionSpaceVertexEquiv B.op X.op (opFunctor.map F) = L.app (op ⦋0⦌) w := by
      rw [← functorOppositeIso_vertex, Equiv.apply_symm_apply]
      have hr : opFunctor.map R ≫ eB.hom = eA.hom ≫ L := by
        rw [hR]
        simp [Rop]
      have h := ConcreteCategory.congr_hom (congr_app hr (op ⦋0⦌)) (opObjEquiv.symm v)
      exact h
    have hPoint := (hPointwise w).pointwise (opObjEquiv.symm x)
    rw [← hVertex, Equiv.symm_apply_apply] at hPoint
    apply (isLimitDiagram_iff_oppositeRightCommaCone P F x).2
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_terminal_iff] at hPoint
    exact hPoint

end

end HigherToposTheory
