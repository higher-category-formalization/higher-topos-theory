module

import HigherToposTheory.Chapter5.IndAmbientArrowsPlacement
public import HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
public import HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
public import HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
public import Mathlib.Data.List.TFAE
import all HigherToposTheory.Chapter5.FilteredSections
import all HigherToposTheory.Chapter5.IndAmbientUniversalProperty
import all HigherToposTheory.Chapter5.IndEquivalenceCriterion
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import LeanFormalizations.Quasicategories.CategoricalInverses
import Mathlib.Tactic.TFAE

/-!
# Characterization of accessible quasicategories

[HTT Definition 5.4.2.1 and Proposition 5.4.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=441).
The common ambient lift retains the value universe of the original Ind-category
and the smallness bound of the original filtered diagram shapes.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v w b

namespace HigherToposTheory

noncomputable section

open IndAmbient

/-- HTT Definition 5.4.2.1, with the small generator and the literal
printed Ind-category in its mapping-space universe. -/
@[expose] def IsKappaAccessibleQuasicategoryOfInd (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory) (e : (indObjects A κ : SSet.{u + 1}) ⟶ C),
    categoricalEquivalences e

set_option linter.checkUnivs false in
/-- Accessibility in a common ambient universe containing the original Ind-category. -/
@[expose] def IsKappaAccessibleQuasicategoryInAmbient
    (C : SSet.{max (u + 1) w}) (κ : Cardinal.{v}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory) (e : ambientInd.{u, v, w} A κ ⟶ C),
    categoricalEquivalences e

/-- At the original ambient universe the two accessibility predicates agree. -/
theorem isKappaAccessibleQuasicategoryInAmbient_iff {C : SSet.{u + 1}} {κ : Cardinal.{v}} :
    IsKappaAccessibleQuasicategoryInAmbient.{u, v, 0} C κ ↔ IsKappaAccessibleQuasicategoryOfInd C κ := by
  let e (A : SSet.{u}) : ambientInd.{u, v, 0} A κ ≅ (indObjects A κ : SSet.{u + 1}) :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.toIso) (by intros; rfl)
  constructor
  · rintro ⟨A, hA, f, hf⟩
    exact ⟨A, hA, (e A).inv ≫ f,
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩
  · rintro ⟨A, hA, f, hf⟩
    exact ⟨A, hA, (e A).hom ≫ f,
      categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf⟩

private theorem exists_small_mapping_model {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory]
    {e : B ⟶ C} (he : categoricalEquivalences e)
    (hsmall : ∀ a b : B _⦋0⦌, FunctorToTypes.Small.{u} (rightMappingSpace a b))
    (x y : C _⦋0⦌) :
    ∃ (M : SSet.{b}) (_ : FunctorToTypes.Small.{u} M) (_ : M.KanComplex)
      (f : rightMappingSpace x y ⟶ M), simplicialGeometricWeakEquivalences f := by
  obtain ⟨g, heg, hge⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hge, heg⟩
  have hff := ((SimplicialMap.isGeometricEquivalence_iff g).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hg)).1
  exact ⟨_, hsmall _ _, rightMappingSpace_kanComplex _ _, rightMappingSpaceMap g x y,
    (fullyFaithful_iff_geometric g).1 hff x y⟩

/-- The actual right mapping space of an accessible category has a model
in the presheaf value universe. -/
theorem IsKappaAccessibleQuasicategoryOfInd.exists_small_rightMappingSpace
    {C : SSet.{u + 1}} [C.Quasicategory] {κ : Cardinal.{v}}
    (h : IsKappaAccessibleQuasicategoryOfInd C κ) (x y : C _⦋0⦌) :
    ∃ (M : SSet.{u}) (f : rightMappingSpace x y ⟶ (SSet.uliftFunctor.{u + 1, u}).obj M),
      simplicialGeometricWeakEquivalences f := by
  obtain ⟨A, _, e, he⟩ := h
  obtain ⟨M, hM, _, f, hf⟩ :=
    exists_small_mapping_model he (small_rightMappingSpace_indObjects A κ) x y
  let : FunctorToTypes.Small.{u} M := hM
  let i := (shrinkLiftIso.{u, u + 1} M).inv
  exact ⟨FunctorToTypes.shrink.{u} M, f ≫ i, simplicialGeometricWeakEquivalences.comp_mem _ _ hf
    (simplicialGeometricWeakEquivalences.of_isIso i)⟩

/-- Accessibility implies local smallness for the actual right mapping spaces. -/
theorem IsKappaAccessibleQuasicategoryInAmbient.locallySmall
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}}
    (h : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ) (x y : C _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  obtain ⟨A, _, e, he⟩ := h
  let : (ambientInd.{u, v, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hs (a b : (ambientInd.{u, v, w} A κ) _⦋0⦌) :
      FunctorToTypes.Small.{u} (rightMappingSpace a b) := by
    obtain ⟨a, rfl⟩ := ULift.up_surjective a
    obtain ⟨b, rfl⟩ := ULift.up_surjective b
    let := small_rightMappingSpace_indObjects A κ a b
    let hs := small_lift.{u + 1, w, u} (rightMappingSpace a b)
    intro d
    let := hs d
    exact small_of_injective (((liftRightMappingSpaceIso.{u + 1, w} a b).app d).symm.toEquiv.injective)
  obtain ⟨M, hM, hMK, f, hf⟩ := exists_small_mapping_model he hs x y
  let : M.KanComplex := hMK
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex _ _
  obtain ⟨g, hgf, hfg⟩ := (geometricEquivalence_iff_homotopyInverse f).1 hf
  exact ⟨M, hM, hMK, g, (geometricEquivalence_iff_homotopyInverse g).2 ⟨f, hfg, hgf⟩⟩

private def liftFullSubcategoryIso {D : SSet.{b}} (P : ObjectProperty D.HomotopyCategory)
    (Q : ObjectProperty (lift.{b, w}.obj D).HomotopyCategory)
    (h : ∀ x : D _⦋0⦌, P (HomotopyCategory.mk x) ↔ Q (HomotopyCategory.mk (ULift.up x))) :
    lift.{b, w}.obj (fullSubcategory D P : SSet.{b}) ≅
      (fullSubcategory (lift.{b, w}.obj D) Q : SSet.{max b w}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun a ↦ ⟨ULift.up a.down.val, fun i ↦ (h (D.map i.op a.down.val)).1 (a.down.property i)⟩
      invFun := fun a ↦ ULift.up ⟨a.val.down, fun i ↦ (h (D.map i.op a.val.down)).2 (a.property i)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (by intros; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The lift of the compact Ind-objects is the actual full subcategory of
objects compact at the original indexing bound in the ambient Ind-category. -/
def IndAmbient.liftCompactIndObjectsIso {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) :
    lift.{u + 1, w}.obj (compactIndObjects A κ : SSet.{u + 1}) ≅
      (smallKappaCompactObjects.{max (u + 1) w, v, u} (ambientInd.{u, v, w} A κ) κ :
        SSet.{max (u + 1) w}) := by
  let D := (indObjects A κ : SSet.{u + 1})
  let E := ambientInd.{u, v, w} A κ
  let : E.Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  let P : ObjectProperty D.HomotopyCategory := fun x ↦
    IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv x)
  let Q : ObjectProperty E.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const (HomotopyCategory.objEquiv x)) κ
  refine liftFullSubcategoryIso P Q (fun a ↦ ?_)
  have hP : IsKappaCompactObject.{u + 1, v, u} κ a ↔ IsKappaCompactVertex.{u, v, u + 1} κ a := by
    have h := isSmallKappaCompact_iff_isKappaCompactObject
      (hasSmallKappaFilteredColimits_indObjects A hκ) (SSet.const a)
    rw [SSet.yonedaEquiv_const] at h
    exact h.symm.trans (isSmallKappaCompact_const_iff_isKappaCompactVertex a κ)
  exact hP.trans ((isKappaCompactVertex_lift_iff.{u, v, w} (B := D) κ a).symm.trans
    (isSmallKappaCompact_const_iff_isKappaCompactVertex.{u, v, max (u + 1) w}
      (D := E) (ULift.up a) κ).symm)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
theorem IndAmbient.liftCompactIndObjectsIso_inclusion {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    (liftCompactIndObjectsIso.{u, v, w} (A := A) hκ).hom ≫
        (smallKappaCompactObjects.{max (u + 1) w, v, u} (ambientInd.{u, v, w} A κ) κ).ι =
      lift.{u + 1, w}.map (compactIndObjects A κ).ι := by
  apply SSet.hom_ext
  intro d
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

private theorem ambientCompactIndObjects_essentiallySmall {A : SSet.{u}} [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    IsEssentiallySmallQuasicategory.{u}
      (smallKappaCompactObjects.{max (u + 1) w, v, u} (ambientInd.{u, v, w} A κ) κ :
        SSet.{max (u + 1) w}) := by
  obtain ⟨M, hM, hq, f, hf⟩ := compactIndObjects_essentiallySmall A hκ
  let : FunctorToTypes.Small.{u} M := hM
  let e := liftCompactIndObjectsIso.{u, v, w} (A := A) hκ
  exact ⟨_, small_lift M, (quasicategory_ulift_iff M).2 hq, lift.map f ≫ e.hom,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hf)
      (categoricalEquivalences.of_isIso e.hom)⟩

private theorem compactVertex_iff_of_categoricalEquivalences
    {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory]
    {κ : Cardinal.{v}} {e : B ⟶ C} (he : SimplicialMap.IsCategoricalEquivalence e) (x : B _⦋0⦌) :
    IsKappaCompactVertex.{u, v, b} κ x ↔
      IsKappaCompactVertex.{u, v, b} κ (e.app (op ⦋0⦌) x) := by
  refine ⟨IsKappaCompactVertex.of_equivalence he, ?_⟩
  intro h K _ hK c hc
  have hec := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he c).2 hc
  exact (geometric_restriction_iff _ _ _).1
    ((compact_test_iff_of_fullyFaithful e ((SimplicialMap.isGeometricEquivalence_iff e).1 he).1 x c).2
      ((geometric_restriction_iff _ _ _).2 (h hK (c ≫ e) hec)))

set_option backward.isDefEq.respectTransparency false in
/-- A given categorical equivalence restricts to the actual full
subcategories of compact objects, over the original functor. -/
theorem exists_equivalence_smallKappaCompactObjects
    {D C : SSet.{b}} [D.Quasicategory] [C.Quasicategory] {τ : Cardinal.{v}}
    (e : D ⟶ C) (he : categoricalEquivalences e) :
    let P := smallKappaCompactObjects.{b, v, u} D τ
    let Q := smallKappaCompactObjects.{b, v, u} C τ
    ∃ m : (P : SSet.{b}) ⟶ (Q : SSet.{b}), categoricalEquivalences m ∧ m ≫ Q.ι = P.ι ≫ e := by
  let P₀ : ObjectProperty D.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{b, v, u} (SSet.const (HomotopyCategory.objEquiv x)) τ
  let Q₀ : ObjectProperty C.HomotopyCategory := fun x ↦
    IsSmallKappaCompact.{b, v, u} (SSet.const (HomotopyCategory.objEquiv x)) τ
  let P := fullSubcategory D P₀
  let Q := fullSubcategory C Q₀
  let he' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he
  obtain ⟨hff, hEss⟩ := (SimplicialMap.isGeometricEquivalence_iff e).1 he'
  have hc (x : D _⦋0⦌) :
      P₀ (HomotopyCategory.mk x) ↔ Q₀ (HomotopyCategory.mk (e.app (op ⦋0⦌) x)) :=
    (isSmallKappaCompact_const_iff_isKappaCompactVertex x τ).trans
      ((compactVertex_iff_of_categoricalEquivalences he' x).trans
        (isSmallKappaCompact_const_iff_isKappaCompactVertex _ τ).symm)
  have hr : Subcomplex.range (P.ι ≫ e) ≤ Q :=
    range_le_fullSubcategory_of_vertices Q₀ _ fun x ↦
      (hc x.val).1 ((mem_fullSubcategory_obj_zero P₀ _).1 x.property)
  let m := Subcomplex.lift (P.ι ≫ e) hr
  have hm : m ≫ Q.ι = P.ι ≫ e := Subcomplex.lift_ι _ _
  refine ⟨m, ?_, hm⟩
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (SimplicialMap.isGeometricEquivalence_iff m).2
  constructor
  · apply (fullyFaithful_iff_geometric m).2
    intro x y
    have hcomp (x y : (P : SSet.{b}) _⦋0⦌) : W (rightMappingSpaceMap (P.ι ≫ e) x y) := by
      rw [rightMappingSpaceMap_comp_book]
      exact W.comp_mem _ _
        ((fullyFaithful_iff_geometric P.ι).1 (isFullyFaithful_fullSubcategory_ι P₀) x y)
        ((fullyFaithful_iff_geometric e).1 hff (P.ι.app _ x) (P.ι.app _ y))
    have hcomp' : ∀ x y, W (rightMappingSpaceMap (m ≫ Q.ι) x y) := hm.symm ▸ hcomp
    have h := hcomp' x y
    rw [rightMappingSpaceMap_comp_book] at h
    let : simplicialGeometricWeakEquivalences.{b}.HasTwoOutOfThreeProperty := by
      rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
      infer_instance
    exact simplicialGeometricWeakEquivalences.of_postcomp _ _
      ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι Q₀) _ _) h
  · refine ⟨fun z ↦ ?_⟩
    let y := HomotopyCategory.objEquiv z
    obtain ⟨x, ⟨i⟩⟩ := (essImage_vertex e y.val).1 (hEss.mem_essImage (HomotopyCategory.mk y.val))
    have hY : Q₀ (HomotopyCategory.mk y.val) := (mem_fullSubcategory_obj_zero Q₀ y.val).1 y.property
    have hX : P₀ (HomotopyCategory.mk x) := (hc x).2 (isSmallKappaCompact_of_retract.{b, v, u} i.retract hY)
    let a : (P : SSet.{b}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P₀ x).2 hX⟩
    have ha : (m.app (op ⦋0⦌) a).val = e.app (op ⦋0⦌) x := rfl
    obtain ⟨hQ⟩ := (isFullyFaithful_fullSubcategory_ι Q₀).ordinary
    exact ⟨HomotopyCategory.mk a, ⟨hQ.preimageIso (eqToIso (congrArg HomotopyCategory.mk ha) ≪≫ i)⟩⟩

private theorem admitsSmallKappaFilteredColimits_of_categoricalEquivalences
    {B C : SSet.{b}} [B.Quasicategory] [C.Quasicategory] {κ : Cardinal.{v}}
    {e : B ⟶ C} (he : categoricalEquivalences e)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{b, v, u} B κ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{b, v, u} C κ := by
  intro I _ hI f
  exact exists_colimitDiagram_of_categoricalEquivalences he (hB hI) f

set_option backward.isDefEq.respectTransparency false in
private theorem accessible_compactObjects_generate
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (h : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ) :
    let Q := smallKappaCompactObjects.{max (u + 1) w, v, u} C κ
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} C κ ∧
      IsEssentiallySmallQuasicategory.{u} (Q : SSet.{max (u + 1) w}) ∧
      GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} Q.ι κ := by
  obtain ⟨A, _, e, he⟩ := h
  let B := ambientInd.{u, v, w} A κ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} B κ :=
    ambientInd_admitsSmallKappaFilteredColimits.{u, v, w} A κ
  have hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} C κ :=
    admitsSmallKappaFilteredColimits_of_categoricalEquivalences he hB
  have hcont : PreservesSmallKappaFilteredColimits.{max (u + 1) w, v, u} e κ :=
    fun _ c hc ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
  obtain ⟨m, hm, _⟩ := exists_equivalence_smallKappaCompactObjects.{u} (τ := κ) e he
  obtain ⟨M, hM, hq, f, hf⟩ := ambientCompactIndObjects_essentiallySmall.{u, v, w} (A := A) hκ
  let j := ambientYoneda.{u, v, w} (A := A) hκ ≫ e
  obtain ⟨_, hcompact, hgen⟩ := (printedInd_equivalenceCriterion_in_ambient hκ e hC hcont).2.1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
  refine ⟨hC, ⟨M, hM, hq, f ≫ m, categoricalEquivalences.comp_mem _ _ hf hm⟩, ?_⟩
  intro P hreplete hclosed himage
  apply hgen P hreplete hclosed
  intro a
  apply himage (a := ⟨j.app (op ⦋0⦌) a, ?_⟩)
  exact (mem_fullSubcategory_obj_zero _ _).2
    ((isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).2 (hcompact a))

private theorem generates_comp_of_categoricalEquivalences {A B C : SSet.{b}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] {κ : Cardinal.{v}}
    {e : A ⟶ B} (he : categoricalEquivalences e) {f : B ⟶ C}
    (h : GeneratesUnderSmallKappaFilteredColimits.{u, v, b} f κ) :
    GeneratesUnderSmallKappaFilteredColimits.{u, v, b} (e ≫ f) κ := by
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).2
  intro P hreplete hclosed himage
  apply h P hreplete hclosed
  intro y
  obtain ⟨x, ⟨i⟩⟩ := (essImage_vertex e y).1 (hEss.mem_essImage (HomotopyCategory.mk y))
  exact hreplete ⟨(mapHomotopyCategory f).mapIso i⟩ (himage x)

set_option backward.isDefEq.respectTransparency false in
private theorem accessible_of_essentiallySmall_compact_generator
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} C κ)
    (P : ObjectProperty C.HomotopyCategory)
    (hsmall : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P : SSet.{max (u + 1) w}))
    (hc : ∀ x : (fullSubcategory C P : SSet.{max (u + 1) w}) _⦋0⦌,
      IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const x.val) κ)
    (hgen : GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} (fullSubcategory C P).ι κ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ := by
  obtain ⟨M, hM, hq, g, hg⟩ := hsmall
  let : M.Quasicategory := hq
  let : FunctorToTypes.Small.{u} M := hM
  let A : SSet.{u} := FunctorToTypes.shrink.{u} M
  let L := lift.{u, max (u + 1) w}
  let i : L.obj A ≅ M := shrinkLiftIso M
  let : InnerFibration i.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : A.Quasicategory := (quasicategory_ulift_iff A).1 (quasicategory_of_innerFibration i.hom)
  let a : ambientSource.{u, w} A ≅ L.obj A :=
    NatIso.ofComponents (fun _ ↦ (Equiv.ulift.trans Equiv.ulift).trans Equiv.ulift.symm |>.toIso)
      (by intros; rfl)
  let j := ambientToRepresentables.{u, v, w} (A := A) hκ
  let Q := fullSubcategory C P
  let : (ambientSource.{u, w} A).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff A).2 inferInstance)
  let : (ambientInd.{u, v, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hj := categoricalEquivalences_ambientToRepresentables.{u, v, w} (A := A) hκ
  obtain ⟨k, hjk, hkj⟩ := (categoricalEquivalences_iff_exists_inverse j).1 hj
  have hk := (categoricalEquivalences_iff_exists_inverse k).2 ⟨j, hkj, hjk⟩
  let q := (j ≫ k ≫ a.hom ≫ i.hom ≫ g : ambientSource.{u, w} A ⟶ (Q : SSet.{max (u + 1) w}))
  have hq' : categoricalEquivalences q :=
    categoricalEquivalences.comp_mem _ _ hj (categoricalEquivalences.comp_mem _ _ hk
      (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso a.hom)
        (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso i.hom) hg)))
  obtain ⟨F, hF, hKan⟩ :=
    IndAmbient.exists_isPointwiseLeftKan hκ hC (k ≫ a.hom ≫ i.hom ≫ g ≫ Q.ι)
  have hcont : PreservesSmallKappaFilteredColimits.{max (u + 1) w, v, u} F κ :=
    IndAmbient.preservesColimits_of_isPointwiseLeftKan hκ hKan
  have hf : ambientYoneda hκ ≫ F = q ≫ Q.ι := by
    rw [← ambientToRepresentables_inclusion, Category.assoc, hF]
    simp only [q, j, Category.assoc]
  refine ⟨A, inferInstance, F, ?_⟩
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  apply (printedInd_equivalenceCriterion_in_ambient hκ F hC hcont).2.2
  dsimp only
  rw [hf]
  refine ⟨?_, fun x ↦ (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).1
    (hc (q.app (op ⦋0⦌) x)), generates_comp_of_categoricalEquivalences hq' hgen⟩
  have hqff := ((SimplicialMap.isGeometricEquivalence_iff q).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hq')).1
  apply (fullyFaithful_iff_geometric (q ≫ Q.ι)).2
  intro x y
  rw [rightMappingSpaceMap_comp_book]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((fullyFaithful_iff_geometric q).1 hqff x y)
    ((fullyFaithful_iff_geometric Q.ι).1 (isFullyFaithful_fullSubcategory_ι P) _ _)

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.2.2.** An actual Ind-presentation, local smallness
with generation by the full compact subcategory, and generation by an
essentially small full subcategory of compact objects are equivalent. -/
theorem isKappaAccessibleQuasicategory_tfae_in_ambient
    (C : SSet.{max (u + 1) w}) [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    List.TFAE [
      IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ,
      (∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y)) ∧
        CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} C κ ∧
        (let Q := smallKappaCompactObjects.{max (u + 1) w, v, u} C κ
         IsEssentiallySmallQuasicategory.{u} (Q : SSet.{max (u + 1) w}) ∧
           GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} Q.ι κ),
      CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u + 1) w, v, u} C κ ∧
        ∃ P : ObjectProperty C.HomotopyCategory,
          IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P : SSet.{max (u + 1) w}) ∧
          (∀ x : (fullSubcategory C P : SSet.{max (u + 1) w}) _⦋0⦌,
            IsSmallKappaCompact.{max (u + 1) w, v, u} (SSet.const x.val) κ) ∧
          GeneratesUnderSmallKappaFilteredColimits.{u, v, max (u + 1) w} (fullSubcategory C P).ι κ] := by
  tfae_have 1 → 2 := fun h ↦ ⟨h.locallySmall, accessible_compactObjects_generate hκ h⟩
  tfae_have 2 → 3 := by
    rintro ⟨_, hC, hsmall, hgen⟩
    exact ⟨hC, _, hsmall, fun x ↦ (mem_fullSubcategory_obj_zero _ _).1 x.property, hgen⟩
  tfae_have 3 → 1 := by
    rintro ⟨hC, P, hsmall, hc, hgen⟩
    exact accessible_of_essentiallySmall_compact_generator hκ hC P hsmall hc hgen
  tfae_finish

end

end HigherToposTheory
