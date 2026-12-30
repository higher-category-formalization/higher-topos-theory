module

public import HigherToposTheory.Chapter5.DenseReflectiveSubcategory
import HigherToposTheory.Chapter5.SimpsonIndSmallColimits
public import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.KappaClosed

/-!
# Accessible presheaf localizations

The direct (1) to (5) implication of [HTT Theorem 5.5.1.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=475)
uses the original Yoneda density cone in the given small Ind presentation.
The same construction applies to (4), using colimits of representables
in the literal Ind-category of a κ-closed source.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (quasicategory_ulift_iff fullyFaithfulSSetULift)
open scoped Simplicial CategoryTheory.Prod

universe u v w b

namespace HigherToposTheory

noncomputable section

open IndAmbient (ambientInd ambientSource ambientYoneda lift liftCone liftCone_diagram
  shrinkLiftIso descendCone liftCone_descendCone isColimitDiagram_liftCone_iff)

set_option linter.checkUnivs false in
/-- Accessibility at some small regular rank, with the original Ind presentation:
the category is equivalent to the literal Ind-category `Ind_κ(A)` of a small
quasicategory `A` (HTT Definition 5.4.2.1 in the form of Proposition 5.4.2.2 (1)).
This is the Ind-presentation form of `IsAccessibleQuasicategory`, which is stated
through a small fully faithful compact generator; the two agree by Proposition
5.4.2.2 (`isKappaAccessibleQuasicategory_tfae_in_ambient`). -/
@[expose] def IsIndAccessibleQuasicategory (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ κ : Cardinal.{u}, κ.IsRegular ∧ IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C κ

set_option linter.checkUnivs false in
/-- HTT Definition 5.5.0.1 with accessibility in the Ind-presentation form
`IsIndAccessibleQuasicategory`; compare `IsPresentableQuasicategory`. -/
@[expose] def IsIndPresentableQuasicategory (C : SSet.{max (u + 1) w}) : Prop :=
  IsIndAccessibleQuasicategory.{u, w} C ∧ PresheafAmbient.AdmitsSmallColimits.{u} C

set_option linter.checkUnivs false in
/-- The actual localization and fully faithful right adjoint. The latter
preserves the original small filtered colimits at a small regular rank. -/
@[expose] def HasAccessiblePresheafLocalization (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ C)
    (G : C ⟶ PresheafAmbient.presheaves.{u, w} A),
    IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧ PreservesSmallKappaFilteredColimits.{max (u + 1) w, u, u} G κ

set_option linter.checkUnivs false in
/-- The endofunctor formulation of clause (5) with the same left and right adjoints. -/
@[expose] def HasKappaContinuousPresheafLocalization (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ (A : SSet.{u}) (_ : A.Quasicategory)
    (L : PresheafAmbient.presheaves.{u, w} A ⟶ C)
    (G : C ⟶ PresheafAmbient.presheaves.{u, w} A),
    IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
      ∃ κ : Cardinal.{u}, κ.IsRegular ∧
        PreservesSmallKappaFilteredColimits.{max (u + 1) w,u,u} (L ≫ G) κ

set_option backward.isDefEq.respectTransparency false in
/-- Composition with the left adjoint gives continuity of the actual
localization endofunctor at the original rank. -/
theorem HasAccessiblePresheafLocalization.hasKappaContinuousPresheafLocalization
    {C : SSet.{max (u + 1) w}} (h : HasAccessiblePresheafLocalization.{u,w} C) :
    HasKappaContinuousPresheafLocalization.{u,w} C := by
  obtain ⟨A, hA, L, G, hAdj, hG, κ, hκ, hCont⟩ := h
  refine ⟨A, hA, L, G, hAdj, hG, κ, hκ, fun hK c hc ↦ ?_⟩
  rw [← Category.assoc]
  exact hCont hK (c ≫ L) (hAdj.isColimitDiagram_comp c hc)

set_option linter.checkUnivs false in
/-- Clause (4) of HTT Theorem 5.5.1.1. The equivalence has the literal Ind
category as its domain. -/
@[expose] def HasKappaClosedIndPresentation (C : SSet.{max (u + 1) w}) : Prop :=
  ∃ (κ : Cardinal.{u}) (A : SSet.{u}) (_ : IsKappaClosed A κ)
    (F : ambientInd.{u,u,w} A κ ⟶ C), categoricalEquivalences F

set_option backward.isDefEq.respectTransparency false in
private theorem adjunction_of_equivalence_and_inverse {C D : SSet.{b}}
    [C.Quasicategory] [D.Quasicategory] {F : C ⟶ D} {G : D ⟶ C}
    (hG : SimplicialMap.IsFullyFaithful G) (h : AreHomotopic (𝟙 C) (F ≫ G)) :
    IsQuasicategoryLeftAdjoint F G := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  obtain ⟨η, hη⟩ := isIso_atVertex_of_naturallyEquivalent
    (show NaturallyEquivalent (𝟙 C) (F ≫ G) from ⟨H, h₀, h₁, fun x ↦ (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH x)⟩)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation F G).2
    ⟨η, (unit_iff_isIso_preHom hG η).2 fun x y ↦ ?_⟩
  have hx : IsIso (eEdge (AdjunctionUnitTransformation.component η x)) := (isIso_eEdge_iff _).2 (hη x)
  exact isIso_preHom _ _

/-- A categorical equivalence of quasicategories is fully faithful. -/
theorem categoricalEquivalences.fullyFaithful {C D : SSet.{b}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e) :
    SimplicialMap.IsFullyFaithful e :=
  ((SimplicialMap.isGeometricEquivalence_iff e).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences e he)).1

/-- A categorical equivalence has an inverse that is adjoint on both sides. -/
theorem categoricalEquivalences.exists_inverse_adjunctions {C D : SSet.{b}}
    [C.Quasicategory] [D.Quasicategory] {e : C ⟶ D} (he : categoricalEquivalences e) :
    ∃ g : D ⟶ C, categoricalEquivalences g ∧
      IsQuasicategoryLeftAdjoint e g ∧ IsQuasicategoryLeftAdjoint g e := by
  obtain ⟨g, heg, hge⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨e, hge, heg⟩
  exact ⟨g, hg,
    adjunction_of_equivalence_and_inverse (categoricalEquivalences.fullyFaithful hg)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 heg.symm),
    adjunction_of_equivalence_and_inverse (categoricalEquivalences.fullyFaithful he)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge.symm)⟩

/-- Full faithfulness of a composite, tested on the right mapping spaces. -/
theorem SimplicialMap.IsFullyFaithful.comp_of_quasicategories {C D E : SSet.{b}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ E}
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  apply (fullyFaithful_iff_geometric (f ≫ g)).2
  intro x y
  rw [rightMappingSpaceMap_comp_book]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    ((fullyFaithful_iff_geometric f).1 hf x y) ((fullyFaithful_iff_geometric g).1 hg _ _)

private abbrev ambientIndProperty (A : SSet.{u}) (κ : Cardinal.{v}) :
    (PresheafAmbient.presheaves.{u, w} A).HomotopyCategory → Prop :=
  fun x ↦ IsIndObject A κ (HomotopyCategory.objEquiv x).down

private abbrev ambientIndFull (A : SSet.{u}) (κ : Cardinal.{v}) :=
  fullSubcategory (PresheafAmbient.presheaves.{u, w} A) (ambientIndProperty.{u,v,w} A κ)

private def ambientIndFullIso (A : SSet.{u}) (κ : Cardinal.{v}) :
    ambientInd.{u,v,w} A κ ≅ (ambientIndFull.{u,v,w} A κ : SSet.{max (u + 1) w}) := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let Q := ambientIndFull.{u,v,w} A κ
  have h (d : SimplexCategoryᵒᵖ) (x : (printedPresheaves A).obj d) :
      x ∈ (indObjects A κ).obj d ↔ ULift.up.{w} x ∈ Q.obj d := by
    change x ∈ (indObjects A κ).obj d ↔
      (show P.obj d from ULift.up x) ∈ (fullSubcategory P (ambientIndProperty A κ)).obj d
    rw [mem_fullSubcategory_obj, mem_fullSubcategory_obj]
    rfl
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, (h d _).1 x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, (h d _).2 x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) ?_
  intros
  rfl

private theorem ambientIndFullIso_inclusion (A : SSet.{u}) (κ : Cardinal.{v}) :
    (ambientIndFullIso.{u,v,w} A κ).hom ≫ (ambientIndFull.{u,v,w} A κ).ι =
      lift.{u+1,w}.map (indObjects A κ).ι := by
  apply SSet.hom_ext
  intro d
  exact ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallKappaFilteredColimits_lift
    {B D : SSet.{u + 1}} [B.Quasicategory] [D.Quasicategory]
    {f : B ⟶ D} {κ : Cardinal.{v}}
    (hf : PreservesSmallKappaFilteredColimits.{u+1,v,u} f κ) :
    PreservesSmallKappaFilteredColimits.{max (u + 1) w,v,u} (lift.{u+1,w}.map f) κ := by
  intro K hsmall hK c hc
  let : (lift.{u+1,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (lift.{u+1,w}.obj D).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : FunctorToTypes.Small.{u + 1} K := fun d ↦ _root_.small_lift.{_,u+1,u} (K.obj d)
  let J := FunctorToTypes.shrink.{u+1} K
  let e := shrinkLiftIso.{u+1,w} K
  let : FunctorToTypes.Small.{u} J := fun d ↦
    small_of_injective (f := fun x ↦ e.hom.app d (ULift.up x))
      ((e.app d).toEquiv.injective.comp ULift.up_injective)
  have hJ : IsKappaFiltered J κ :=
    (isKappaFiltered_iff_shared _ _).2
      ((LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff J κ).1
        ((isKappaFiltered_iff_shared _ _).1 ((isKappaFiltered_iff_of_iso e κ).2 hK)))
  let t := simplicialRightConeFunctor.map e.hom
  let q := descendCone.{u+1,w} (t ≫ c)
  have hq : IsColimitDiagram q := by
    apply (isColimitDiagram_liftCone_iff.{u+1,w} q).1
    rw [liftCone_descendCone]
    exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) c).1 hc
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) (c ≫ lift.{u+1,w}.map f)).2
  change IsColimitDiagram (t ≫ c ≫ lift.{u+1,w}.map f)
  rw [← Category.assoc, ← liftCone_descendCone.{u+1,w} (t ≫ c)]
  have hcomp : liftCone.{u+1,w} q ≫ lift.{u+1,w}.map f = liftCone.{u+1,w} (q ≫ f) := by
    rw [liftCone, liftCone, Functor.map_comp, Category.assoc]
  exact hcomp.symm ▸ (isColimitDiagram_liftCone_iff (q ≫ f)).2 (hf hJ q hq)

private abbrev ambientIndDensityDiagram (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (X : (PresheafAmbient.presheaves.{u,w} A) _⦋0⦌) :
    PresheafAmbient.densityIndex.{u,w} A X ⟶ ambientInd.{u,v,w} A κ :=
  PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u,w} A)
    (SSet.const X : Δ[0] ⟶ _) ≫ ambientYoneda (A := A) hκ

private abbrev HasIndDensityColimits (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) : Prop :=
  ∀ X : (PresheafAmbient.presheaves.{u,w} A) _⦋0⦌,
    let K := PresheafAmbient.densityIndex.{u,w} A X
    ∃ q : simplicialRightCone K ⟶ ambientInd.{u,v,w} A κ,
      simplicialRightConeDiagram.app K ≫ q = ambientIndDensityDiagram A hκ X ∧ IsColimitDiagram q

set_option backward.isDefEq.respectTransparency false in
private theorem exists_reflector_of_ind_density (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (hC : HasIndDensityColimits.{u,v,w} A hκ) :
    IsReflectiveSubcategory (ambientIndProperty.{u,v,w} A κ) := by
  let P := PresheafAmbient.presheaves.{u,w} A
  let Q := ambientIndFull.{u,v,w} A κ
  let B := ambientInd.{u,v,w} A κ
  let e := ambientIndFullIso.{u,v,w} A κ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  apply isReflectiveSubcategory_of_forall_exists_isLocalizationMorphism
  intro X
  let K := PresheafAmbient.densityIndex A X
  let c := PresheafAmbient.densityCone A X
  let d := PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u,w} A)
    (SSet.const X : Δ[0] ⟶ P) ≫ ambientYoneda (A := A) hκ
  let : FunctorToTypes.Small.{u} K := PresheafAmbient.densityIndex_small A X
  obtain ⟨q, hq, hcol⟩ := hC X
  refine exists_localizationMorphism_of_colimit_presentation _ (d ≫ e.hom)
    c (PresheafAmbient.isColimitDiagram_densityCone A X) ?_ (q ≫ e.hom)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom) q).2 hcol)
    (by rw [← Category.assoc, hq]) X (PointwiseKanExtension.linkEvaluation_inr ..)
  change simplicialRightConeDiagram.app K ≫ c = (d ≫ e.hom) ≫ Q.ι
  rw [Category.assoc, ambientIndFullIso_inclusion]
  simp only [d, Category.assoc, ambientYoneda, ← Functor.map_comp, printedIndYoneda_ι]
  exact PointwiseKanExtension.linkEvaluation_inl ..

set_option backward.isDefEq.respectTransparency false in
private theorem exists_accessiblePresheafReflector_of_indEquivalence
    {A : SSet.{u}} [A.Quasicategory] {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {f : ambientInd.{u,u,w} A κ ⟶ C}
    {g : C ⟶ ambientInd.{u,u,w} A κ} (hg : categoricalEquivalences g)
    (hfg : IsQuasicategoryLeftAdjoint f g) (hDensity : HasIndDensityColimits.{u,u,w} A hκ) :
    let G := g ≫ lift.{u+1,w}.map (indObjects A κ).ι
    ∃ L : PresheafAmbient.presheaves.{u,w} A ⟶ C,
      IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G κ := by
  let B := ambientInd.{u,u,w} A κ
  let Q := ambientIndFull.{u,u,w} A κ
  let e := ambientIndFullIso.{u,u,w} A κ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (Q : SSet.{max (u + 1) w}).Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨l, hl⟩ := exists_reflector_of_ind_density A hκ hDensity
  have hE : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    adjunction_of_equivalence_and_inverse (categoricalEquivalences.fullyFaithful
      (categoricalEquivalences.of_isIso e.hom))
      (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
  rw [← ambientIndFullIso_inclusion]
  refine ⟨(l ≫ e.inv) ≫ f,
    isQuasicategoryLeftAdjoint_comp _ _ _ _
      (isQuasicategoryLeftAdjoint_comp _ _ _ _ hl hE) hfg,
    SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful hg)
      (SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful
        (categoricalEquivalences.of_isIso e.hom)) (isFullyFaithful_fullSubcategory_ι _)), ?_⟩
  intro K hKsmall hK c hc
  rw [ambientIndFullIso_inclusion, ← Category.assoc]
  exact preservesSmallKappaFilteredColimits_lift
    (f := (indObjects A κ).ι) isColimitDiagram_indObjects_inclusion
    hK (c ≫ g) ((isColimitDiagram_comp_iff_of_categoricalEquivalences hg c).2 hc)

set_option backward.isDefEq.respectTransparency false in
/-- Small colimits and the supplied Ind equivalence give a presheaf
reflector. Its right adjoint is the inverse equivalence followed by the
original Ind inclusion, and it is continuous at the supplied rank. -/
theorem exists_accessiblePresheafReflector_of_indPresentation
    {A : SSet.{u}} [A.Quasicategory] {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) {f : ambientInd.{u,u,w} A κ ⟶ C}
    (hf : categoricalEquivalences f) (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) :
    ∃ g : C ⟶ ambientInd.{u,u,w} A κ,
      IsQuasicategoryLeftAdjoint f g ∧ categoricalEquivalences g ∧
      ∃ L : PresheafAmbient.presheaves.{u,w} A ⟶ C,
        let G := g ≫ lift.{u+1,w}.map (indObjects A κ).ι
        IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
          PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} G κ := by
  let B := ambientInd.{u,u,w} A κ
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨g, hg, hfg, hgf⟩ := categoricalEquivalences.exists_inverse_adjunctions hf
  have hLoc : IsLocalizationFunctor g := ⟨f, hgf, categoricalEquivalences.fullyFaithful hf⟩
  have hB : PresheafAmbient.AdmitsSmallColimits.{u} B :=
    fun d ↦ hLoc.hasColimitsOfShape (fun p ↦ hC p) d
  have hDensity : HasIndDensityColimits.{u,u,w} A hκ := fun X ↦ by
    let : FunctorToTypes.Small.{u} (PresheafAmbient.densityIndex.{u,w} A X) :=
      PresheafAmbient.densityIndex_small A X
    exact hB (ambientIndDensityDiagram A hκ X)
  obtain ⟨L, hAdj, hG, hCont⟩ := exists_accessiblePresheafReflector_of_indEquivalence hκ hg hfg hDensity
  exact ⟨g, hfg, hg, L, hAdj, hG, hCont⟩

/-- The direct (1) to (5) implication with the fully faithful right
adjoint continuous at the original accessibility rank. -/
theorem IsIndPresentableQuasicategory.hasAccessiblePresheafLocalization
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : IsIndPresentableQuasicategory.{u,w} C) : HasAccessiblePresheafLocalization.{u,w} C := by
  obtain ⟨⟨κ, hκ, A, hA, f, hf⟩, hC⟩ := h
  let : A.Quasicategory := hA
  obtain ⟨g, _, _, L, hAdj, hG, hCont⟩ := exists_accessiblePresheafReflector_of_indPresentation hκ hf hC
  exact ⟨A, hA, L, _, hAdj, hG, κ, hκ, hCont⟩

/-- The direct (1) to (5) implication with clause (5) expressed using
the actual localization endofunctor. -/
theorem IsIndPresentableQuasicategory.hasKappaContinuousPresheafLocalization
    {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (h : IsIndPresentableQuasicategory.{u,w} C) : HasKappaContinuousPresheafLocalization.{u,w} C :=
  h.hasAccessiblePresheafLocalization.hasKappaContinuousPresheafLocalization

set_option backward.isDefEq.respectTransparency false in
private theorem hasIndDensityColimits_of_kappaClosed
    {A : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ) :
    letI := hA.quasicategory
    HasIndDensityColimits.{u,u,w} A hA.isRegular := by
  let : A.Quasicategory := hA.quasicategory
  intro X
  obtain ⟨x, rfl⟩ := ULift.up_surjective X
  let J := printedYonedaDensityIndex A x
  let K := PresheafAmbient.densityIndex.{u,w} A (ULift.up x)
  let e := PresheafAmbient.densityIndexIso.{u,w} A x
  let d := printedYonedaDensityProjection A x
  let : FunctorToTypes.Small.{u} J := printedYonedaDensityIndex_degreewiseSmall A x
  obtain ⟨q, hq, hcol⟩ := exists_colimit_on_indYoneda_of_kappaClosed hA d
  let : (ambientInd.{u,u,w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  refine ⟨simplicialRightConeFunctor.map e.inv ≫ liftCone.{u+1,w} q, ?_,
    (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.inv) _).1
      ((isColimitDiagram_liftCone_iff q).2 hcol)⟩
  change simplicialRightConeDiagram.app K ≫ simplicialRightConeFunctor.map e.inv ≫ liftCone q =
    ambientIndDensityDiagram A hA.isRegular (ULift.up x)
  have he : e.hom ≫ PointwiseKanExtension.linkProjection (PresheafAmbient.yoneda.{u,w} A)
      (SSet.const (ULift.up x) : Δ[0] ⟶ PresheafAmbient.presheaves.{u,w} A) =
      lift.{u+1,w}.map d := PresheafAmbient.densityIndexIso_projection A x
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc, liftCone_diagram, hq, Functor.map_comp, ← he, Category.assoc e.hom,
    Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- For the literal Ind-category of a small κ-closed source, the accessible
right adjoint is the original full-subcategory inclusion into presheaves. -/
theorem IsKappaClosed.exists_indPresheafReflector
    {A : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ) :
    let I := ambientInd.{u,u,w} A κ
    let j := lift.{u+1,w}.map (indObjects A κ).ι
    ∃ L : PresheafAmbient.presheaves.{u,w} A ⟶ I,
      IsQuasicategoryLeftAdjoint L j ∧ SimplicialMap.IsFullyFaithful j ∧
        PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} j κ := by
  let : A.Quasicategory := hA.quasicategory
  let I := ambientInd.{u,u,w} A κ
  let : I.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hAdj : IsQuasicategoryLeftAdjoint (𝟙 I) (𝟙 I) :=
    adjunction_of_equivalence_and_inverse
      (categoricalEquivalences.fullyFaithful (categoricalEquivalences.id_mem I))
      (by rw [Category.id_comp]; exact AreHomotopic.refl _)
  simpa only [Category.id_comp] using
    exists_accessiblePresheafReflector_of_indEquivalence hA.isRegular
      (categoricalEquivalences.id_mem I) hAdj (hasIndDensityColimits_of_kappaClosed hA)

/-- An Ind presentation by a κ-closed small source gives an accessible
presheaf localization. Its density colimits are obtained by gluing the
κ-small colimits of Yoneda diagrams over their original filtered nerve. -/
theorem HasKappaClosedIndPresentation.hasAccessiblePresheafLocalization
    {C : SSet.{max (u+1) w}} [C.Quasicategory] (h : HasKappaClosedIndPresentation.{u,w} C) :
    HasAccessiblePresheafLocalization.{u,w} C := by
  obtain ⟨κ, A, hA, f, hf⟩ := h
  let : A.Quasicategory := hA.quasicategory
  let : (ambientInd.{u,u,w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨g, hg, hfg, _⟩ := categoricalEquivalences.exists_inverse_adjunctions hf
  obtain ⟨L, hAdj, hG, hCont⟩ := exists_accessiblePresheafReflector_of_indEquivalence
    hA.isRegular hg hfg (hasIndDensityColimits_of_kappaClosed hA)
  exact ⟨A, hA.quasicategory, L, _, hAdj, hG, κ, hA.isRegular, hCont⟩

end

end HigherToposTheory
