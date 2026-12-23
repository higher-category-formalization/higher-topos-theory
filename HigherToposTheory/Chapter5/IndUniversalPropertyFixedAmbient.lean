module

import all HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter1.SimplicialCones
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.PresheafUniversalProperty
import all HigherToposTheory.Chapter5.ColimitArrowFamilyRecognition
import all HigherToposTheory.Chapter5.PrintedRepresentableArrowColimits
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# The universal property of Ind-objects

[HTT Lemma 5.3.5.8 and Proposition 5.3.5.10, printed pp. 405–406](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=423).
The target lies in the ambient universe of the literal Ind-category. The
diagram shapes are degreewise small in the universe of the original category.
The restriction uses the literal Yoneda corestriction.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (cocartesianFibrations_of_isTerminal
  rightFibrations sectionSpace sectionSpaceRestriction)
open HigherToposTheory.PresheafArrowColimit
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory.IndUniversalProperty

noncomputable section

open PointwiseKanExtension

/-- The full subcategory of `κ`-continuous functors on the original Ind-category. -/
def continuousFunctors (A : SSet.{u}) (κ : Cardinal.{v}) (D : SSet.{u + 1}) :
    ((ihom (indObjects A κ : SSet.{u + 1})).obj D).Subcomplex :=
  fullSubcategory _ fun x ↦ PreservesSmallKappaFilteredColimits.{u + 1, v, u}
    ((functionSpaceVertexEquiv (indObjects A κ : SSet.{u + 1}) D).symm
      (SSet.HomotopyCategory.objEquiv x)) κ

/-- Membership in the continuous functor subcategory tests the original functor. -/
@[simp] theorem mem_continuousFunctors_obj_zero (A : SSet.{u}) (κ : Cardinal.{v}) (D : SSet.{u + 1})
    (f : ((ihom (indObjects A κ : SSet.{u + 1})).obj D) _⦋0⦌) :
    f ∈ (continuousFunctors A κ D).obj (op ⦋0⦌) ↔
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} ((functionSpaceVertexEquiv _ _).symm f) κ := by
  unfold continuousFunctors
  rw [mem_fullSubcategory_obj_zero]
  rfl

/-- Restriction along the original Yoneda corestriction, in every simplicial degree. -/
def yonedaRestriction (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (D : SSet.{u + 1}) :
    (continuousFunctors A κ D : SSet.{u + 1}) ⟶
      (ihom ((SSet.uliftFunctor.{u + 1, u}).obj A)).obj D :=
  (continuousFunctors A κ D).ι ≫ (pre (printedIndYoneda A hκ)).app D

theorem yonedaRestriction_eq (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (D : SSet.{u + 1}) :
    yonedaRestriction A hκ D =
      (continuousFunctors A κ D).ι ≫ (pre (printedIndYoneda A hκ)).app D := by
  unfold yonedaRestriction
  rfl

/-- Postcomposition with a continuous functor restricts to the continuous
functor subcategories. -/
def continuousPostcomp (A : SSet.{u}) {κ : Cardinal.{v}} {D E : SSet.{u + 1}}
    {g : D ⟶ E} (hg : PreservesSmallKappaFilteredColimits.{u + 1, v, u} g κ) :
    (continuousFunctors A κ D : SSet.{u + 1}) ⟶ (continuousFunctors A κ E : SSet.{u + 1}) :=
  Subcomplex.lift ((continuousFunctors A κ D).ι ≫ (ihom (indObjects A κ : SSet.{u + 1})).map g) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    let B := (indObjects A κ : SSet.{u + 1})
    let f := (functionSpaceVertexEquiv B D).symm x.val
    change PreservesSmallKappaFilteredColimits.{u + 1, v, u}
      ((functionSpaceVertexEquiv B E).symm (((ihom B).map g).app (op ⦋0⦌) x.val)) κ
    have hfg : ((ihom B).map g).app (op ⦋0⦌) x.val = functionSpaceVertexEquiv B E (f ≫ g) := by
      rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    rw [hfg, Equiv.symm_apply_apply]
    have hx : PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ :=
      (mem_continuousFunctors_obj_zero A κ D x.val).1 x.property
    intro K _ hK c hc
    exact (congrArg (fun q : simplicialRightCone K ⟶ E ↦ IsColimitDiagram q)
      (Category.assoc c f g)).mp (hg hK (c ≫ f) (hx hK c hc)))

/-- Restriction along the original Yoneda map commutes with continuous
postcomposition as a map of simplicial sets. -/
theorem yonedaRestriction_naturality (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {D E : SSet.{u + 1}} {g : D ⟶ E}
    (hg : PreservesSmallKappaFilteredColimits.{u + 1, v, u} g κ) :
    continuousPostcomp A hg ≫ yonedaRestriction A hκ E =
      yonedaRestriction A hκ D ≫ (ihom ((SSet.uliftFunctor.{u + 1, u}).obj A)).map g := by
  have hPost : continuousPostcomp A hg ≫ (continuousFunctors A κ E).ι =
      (continuousFunctors A κ D).ι ≫ (ihom (indObjects A κ : SSet.{u + 1})).map g :=
    Subcomplex.lift_ι _ _
  rw [yonedaRestriction_eq, yonedaRestriction_eq, ← Category.assoc, hPost, Category.assoc,
    (pre (printedIndYoneda A hκ)).naturality, ← Category.assoc]

/-- Membership in the essential image of the literal Yoneda corestriction,
as a property of objects of the Ind homotopy category. -/
abbrev representativeVertices (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    ObjectProperty (indObjects A κ : SSet.{u + 1}).HomotopyCategory :=
  (SSet.mapHomotopyCategory (printedIndYoneda A hκ)).essImage

/-- The full subcategory spanned by the essential image of Yoneda. -/
abbrev representables (A : SSet.{u}) [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular) :=
  fullSubcategory (indObjects A κ : SSet.{u + 1}) (representativeVertices A hκ)

set_option backward.isDefEq.respectTransparency false in
private theorem reflectsColimit_fullSubcategory {B K : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) (c : simplicialRightCone K ⟶ (fullSubcategory B P : SSet.{u}))
    (h : IsColimitDiagram (c ≫ (fullSubcategory B P).ι)) : IsColimitDiagram c := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let a := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have ha : (simplicialUndercategoryVertexEquiv p a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hb : IsInfinityColimit (p ≫ (fullSubcategory B P).ι)
      ((simplicialUndercategoryPostcomp p (fullSubcategory B P).ι).app (op ⦋0⦌) a) := by
    rwa [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp, ha]
  exact ha ▸ (isInfinityColimit_iff_isColimitDiagram p a).1 (isInfinityColimit_of_fullSubcategory P p a hb)

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_linkPostcomp_fullSubcategory {A B S : SSet.{u}}
    (P : ObjectProperty B.HomotopyCategory) {i : A ⟶ (fullSubcategory B P : SSet.{u})}
    {σ : S ⟶ (fullSubcategory B P : SSet.{u})} {i' : A ⟶ B} {τ : S ⟶ B}
    (w : i ≫ (fullSubcategory B P).ι = 𝟙 A ≫ i') (h : σ ≫ (fullSubcategory B P).ι = τ) :
    IsIso (linkPostcomp w h) := by
  have hi : i ≫ (fullSubcategory B P).ι = i' := w.trans (Category.id_comp _)
  subst i'
  subst τ
  let I := (fullSubcategory B P).ι
  let m := linkPostcomp (g₀ := 𝟙 A) (Category.id_comp (i ≫ I)).symm
    (rfl : σ ≫ I = _)
  let c := linkEvaluation (i ≫ I) (σ ≫ I)
  let j := linkProjection (i ≫ I) (σ ≫ I)
  have hr : Subcomplex.range c ≤ fullSubcategory B P := by
    apply simplicialJoin_range_le_fullSubcategory P c
    · rw [linkEvaluation_inl]
      rintro d _ ⟨x, rfl⟩
      exact (i.app d (j.app d x)).property
    · rw [linkEvaluation_inr]
      rintro d _ ⟨x, rfl⟩
      exact (σ.app d x).property
  let l := Subcomplex.lift c hr
  have h₀ : simplicialJoinInl _ _ ≫ l = j ≫ i := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inl, Category.assoc]
  have h₁ : simplicialJoinInr _ _ ≫ l = σ := by
    apply (cancel_mono I).1
    rw [Category.assoc, Subcomplex.lift_ι, linkEvaluation_inr]
  let n := FullInclusionKanExtension.linkMapFromCone j l h₀ h₁
  have hm₀ : m ≫ j = linkProjection i σ := (linkPostcomp_projection _ _).trans (Category.comp_id _)
  have hm₁ : simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫ c = linkEvaluation i σ ≫ I :=
    linkPostcomp_evaluation _ _
  have hn₀ : n ≫ linkProjection i σ = j := FullInclusionKanExtension.linkMapFromCone_projection ..
  have hn₁ : simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ = l :=
    FullInclusionKanExtension.linkMapFromCone_evaluation ..
  refine ⟨⟨n, FullInclusionKanExtension.linkMap_ext ?_ ?_, FullInclusionKanExtension.linkMap_ext ?_ ?_⟩⟩
  · rw [Category.assoc, hn₀, hm₀, Category.id_comp]
  · apply (cancel_mono I).1
    have hmn : (m ≫ n) ×ₘ 𝟙 S = (m ×ₘ 𝟙 S) ≫ (n ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change (simplicialJoinBifunctor.map ((m ≫ n) ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I = _
    rw [hmn, CategoryTheory.Functor.map_comp]
    calc
      _ = simplicialJoinBifunctor.map (m ×ₘ 𝟙 S) ≫
          (simplicialJoinBifunctor.map (n ×ₘ 𝟙 S) ≫ linkEvaluation i σ) ≫ I := by
        simp only [Category.assoc]
      _ = linkEvaluation i σ ≫ I := by rw [hn₁, Subcomplex.lift_ι, hm₁]
      _ = _ := by rw [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  · rw [Category.assoc, hm₀, hn₀, Category.id_comp]
  · have hnm : (n ≫ m) ×ₘ 𝟙 S = (n ×ₘ 𝟙 S) ≫ (m ×ₘ 𝟙 S) := by
      rw [prod_comp, Category.comp_id]
    change simplicialJoinBifunctor.map ((n ≫ m) ×ₘ 𝟙 S) ≫ c = _
    rw [hnm, Functor.map_comp, Category.assoc, hm₁, ← Category.assoc,
      hn₁, Subcomplex.lift_ι, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

variable {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)

private abbrev Ind := (indObjects A κ : SSet.{u + 1})

private abbrev commaIndex (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :=
  relativeLink (printedIndYoneda A hκ) (SSet.const x : Δ[0] ⟶ Ind)

private def commaToDensity (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    commaIndex hκ x ⟶ printedYonedaDensityIndex A x.val :=
  linkPostcomp (g₀ := 𝟙 _) ((printedIndYoneda_ι A hκ).trans (Category.id_comp _).symm)
    (SSet.const_comp x (indObjects A κ).ι)

private theorem isIso_commaToDensity (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    IsIso (commaToDensity hκ x) := by
  unfold commaToDensity
  exact isIso_linkPostcomp_fullSubcategory _ _ _

private theorem commaIndex_small (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    FunctorToTypes.Small.{u} (commaIndex hκ x) := by
  let := isIso_commaToDensity hκ x
  let := printedYonedaDensityIndex_degreewiseSmall A x.val
  intro d
  exact small_of_injective ((asIso (commaToDensity hκ x)).app d).toEquiv.injective

private theorem commaIndex_filtered (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    IsKappaFiltered (commaIndex hκ x) κ := by
  let := isIso_commaToDensity hκ x
  exact (isKappaFiltered_iff_of_iso (asIso (commaToDensity hκ x)) κ).2
    ((mem_indObjects_obj_zero _ _ _).1 x.property).isKappaFiltered_printedYonedaDensityIndex

private theorem isColimitDiagram_comma (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation (printedIndYoneda A hκ) (SSet.const x)) := by
  apply reflectsColimit_fullSubcategory
  have h := linkPostcomp_evaluation
    ((printedIndYoneda_ι A hκ).trans (Category.id_comp _).symm)
    (SSet.const_comp (X := (Δ[0] : SSet.{u + 1})) x (indObjects A κ).ι)
  rw [← h]
  let := isIso_commaToDensity hκ x
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso (commaToDensity hκ x)) _).1
    (isColimitDiagram_printedYonedaDensityCone A x.val)

private abbrev literalRepresentables :=
  fullVertexImage (printedIndYoneda A hκ)

private def toRepresentables :
    (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ (representables A hκ : SSet.{u + 1}) :=
  Subcomplex.lift (printedIndYoneda A hκ)
    (range_le_fullSubcategory_of_vertices (representativeVertices A hκ) _ fun x ↦
      ⟨SSet.HomotopyCategory.mk x, ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk _ _)⟩⟩)

private theorem toRepresentables_ι :
    toRepresentables (A := A) hκ ≫ (representables A hκ).ι = printedIndYoneda A hκ :=
  Subcomplex.lift_ι _ _

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_toRepresentables :
    SSet.categoricalEquivalences (toRepresentables (A := A) hκ) := by
  let j := toRepresentables (A := A) hκ
  let i := (representables A hκ).ι
  let : ((SSet.uliftFunctor.{u + 1, u}).obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  apply (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse j).2
  refine ⟨⟨?_⟩, ?_⟩
  · intro y
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      have hy : representativeVertices A hκ (SSet.HomotopyCategory.mk y.val) :=
        (mem_fullSubcategory_obj_zero _ _).1 y.property
      obtain ⟨x, ⟨e⟩⟩ := hy
      obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (representativeVertices A hκ)).ordinary
      have hj : SSet.mapHomotopyCategory j ⋙ SSet.mapHomotopyCategory i =
          SSet.mapHomotopyCategory (printedIndYoneda A hκ) := by
        change ((SSet.hoFunctor.map j) ≫ (SSet.hoFunctor.map i)).toFunctor = _
        rw [← Functor.map_comp, toRepresentables_ι]
        rfl
      have ey : (SSet.mapHomotopyCategory i).obj (SSet.HomotopyCategory.mk y) =
          SSet.HomotopyCategory.mk y.val := SSet.mapHomotopyCategory_obj_mk i y
      refine ⟨x, ⟨ff.preimageIso ?_⟩⟩
      change (SSet.mapHomotopyCategory j ⋙ SSet.mapHomotopyCategory i).obj x ≅ _
      rw [hj, ey]
      exact e
  · intro x y
    have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      (printedIndYoneda_isFullyFaithful A hκ) x y
    rw [← toRepresentables_ι hκ, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp] at hm
    let := isIso_rightMappingSpaceMap_fullSubcategory_ι (representativeVertices A hκ)
      (j.app (op ⦋0⦌) x) (j.app (op ⦋0⦌) y)
    exact (hasSimplicialHomotopyInverse_comp_isIso_iff _ _).1 hm

private abbrev commaToFull {R : SSet.{u + 1}} {i : R ⟶ (Ind (A := A) (κ := κ))}
    {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ R} (w : printedIndYoneda A hκ = j ≫ i)
    (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    commaIndex hκ x ⟶ relativeLink i (SSet.const x : Δ[0] ⟶ Ind) :=
  linkPostcomp ((Category.comp_id _).trans w) (Category.comp_id (SSet.const x))

private theorem cofinal_commaToFull {R : SSet.{u + 1}} [R.Quasicategory]
    {i : R ⟶ (Ind (A := A) (κ := κ))} {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ R}
    (w : printedIndYoneda A hκ = j ≫ i) (hj : SSet.categoricalEquivalences j)
    (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    IsCofinal (commaToFull hκ w x) :=
  isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_linkPostcomp_over_identity _ _ w hj _))

private theorem isColimitDiagram_commaToFull_iff
    {R D : SSet.{u + 1}} [R.Quasicategory] [D.Quasicategory]
    {i : R ⟶ (Ind (A := A) (κ := κ))} {j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ R}
    (w : printedIndYoneda A hκ = j ≫ i) (hj : SSet.categoricalEquivalences j)
    (f : Ind ⟶ D) (x : (Ind (A := A) (κ := κ)) _⦋0⦌) :
    IsColimitDiagram (linkEvaluation i (SSet.const x : Δ[0] ⟶ Ind) ≫ f) ↔
      IsColimitDiagram (linkEvaluation (printedIndYoneda A hκ) (SSet.const x : Δ[0] ⟶ Ind) ≫ f) := by
  refine (isColimitDiagram_restrict_iff (cofinal_commaToFull hκ w hj x) _).trans ?_
  rw [← Category.assoc]
  rw [linkPostcomp_evaluation, Category.comp_id]

private theorem categoricalFibrations_terminal (D : SSet.{u}) [D.Quasicategory] :
    SSet.categoricalFibrations (terminal.from D) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
    ((isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isTerminal (terminal.from D) terminalIsTerminal)).quasicategoryIsofibrations

private theorem hasPointwiseExtensions
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    HasPointwiseExtensions (representativeVertices A hκ) (terminal.from D)
      (terminal.from (Ind (A := A) (κ := κ))) := by
  let P := representativeVertices A hκ
  let i := (representables A hκ).ι
  let p := terminal.from D
  let G := terminal.from (Ind (A := A) (κ := κ))
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  intro f hf
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f p G (categoricalFibrations_terminal D) hf).2
  intro x
  let aux (z : (Δ[0] : SSet.{u + 1}) ⟶ Ind) (hz : z = SSet.const x) :
      ∃ c : simplicialRightCone (relativeLink i z) ⟶ D,
        simplicialRightConeDiagram.app (relativeLink i z) ≫ c = linkProjection i z ≫ f ∧
          IsColimitDiagram c := by
    subst z
    let m := commaToFull hκ (toRepresentables_ι hκ).symm x
    let := commaIndex_small hκ x
    obtain ⟨c, hc, hcol⟩ := hD (commaIndex_filtered hκ x) (m ≫ linkProjection i (SSet.const x) ≫ f)
    have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
      (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
    obtain ⟨q, hq, _, hqc⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration p hp
      (cofinal_commaToFull hκ (toRepresentables_ι hκ).symm (categoricalEquivalences_toRepresentables (A := A) hκ) x)
      (linkProjection i (SSet.const x) ≫ f)
      (terminal.from _) (terminalIsTerminal.hom_ext _ _)
      ⟨c, hc, terminalIsTerminal.hom_ext _ _, (PresheafUniversalProperty.colimitDiagram_terminal_iff c).1 hcol⟩
    exact ⟨q, hq, (PresheafUniversalProperty.colimitDiagram_terminal_iff q).2 hqc⟩
  obtain ⟨q, hq, hqc⟩ := aux _ (SSet.yonedaEquiv_symm_zero x)
  exact ⟨q, hq, terminalIsTerminal.hom_ext _ _, (FullInclusionKanExtension.absolute_iff_relative q).2 hqc⟩

private theorem isPointwiseLeftKan_of_preserves
    {D : SSet.{u + 1}} [D.Quasicategory] {f : (Ind (A := A) (κ := κ)) ⟶ D}
    (hf : PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f := by
  intro x
  have aux (z : (Δ[0] : SSet.{u + 1}) ⟶ Ind) (hz : z = SSet.const x) :
      IsColimitDiagram (linkEvaluation (representables A hκ).ι z ≫ f) := by
    subst z
    apply (isColimitDiagram_commaToFull_iff hκ (toRepresentables_ι hκ).symm
      (categoricalEquivalences_toRepresentables (A := A) hκ) f x).2
    let := commaIndex_small hκ x
    exact hf (commaIndex_filtered hκ x) _ (isColimitDiagram_comma hκ x)
  exact aux _ (SSet.yonedaEquiv_symm_zero x)

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem fixedSource_classifiedBy_indEvaluation (a : A _⦋0⦌) :
    LeftFibrationCovariantZigzag (Over.mk (fixedSourceArrowsTarget (printedIndYonedaVertex hκ a)))
      ((Over.pullback (printedIndEvaluation κ a)).obj (Over.mk pointedSpacesProjection)) := by
  let y := printedIndYonedaVertex hκ a
  let s : (Δ[0] : SSet.{u + 1}) ⟶ Ind := SSet.const y
  let P := Over.mk (simplicialUndercategoryProjection s)
  let Q := Over.mk (fixedSourceArrowsTarget y)
  let h : s = SSet.const y := rfl
  let f : P ⟶ Q := Over.homMk (undercategoryToFixedSource h) (undercategoryToFixedSource_projection h)
  have hp : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection s)
  have hq : leftFibrations Q.hom := leftFibrations_fixedSourceArrowsTarget y
  have hf : categoricalEquivalences f.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared s).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows y)
  have hz := LeftFibrationCovariantZigzag.of_vertexFibres f hp hq (fun v ↦
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (core_fiber_comparison_homotopyEquivalence hp hq f.left f.w v hf))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz)
    (printedIndEvaluation_corepresentable hκ a)

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem contravariant_indYonedaArrowFamilyRestriction
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (q : simplicialRightCone K ⟶ (Ind (A := A) (κ := κ))) (hq : IsColimitDiagram q) :
    contravariantHEquivalences _
      (arrowFamilyRestriction (literalRepresentables (A := A) hκ).ι q (simplicialRightConeDiagram.app K)) := by
  let i := (literalRepresentables (A := A) hκ).ι
  let j := simplicialRightConeDiagram.app K
  apply contravariant_arrowFamilyRestriction_of_fibers
  intro r
  have hr : r.val ∈ Set.range ((printedIndYoneda A hκ).app (op ⦋0⦌)) :=
    (mem_fullSubcategory_obj_zero _ r.val).1 r.property
  obtain ⟨a, ha⟩ := hr
  obtain ⟨a, rfl⟩ := ULift.up_surjective a
  let v : (Δ[0] : SSet.{u + 1}) ⟶ (literalRepresentables (A := A) hκ : SSet.{u + 1}) := SSet.const r
  have hv : v ≫ i = SSet.const (printedIndYonedaVertex hκ a) :=
    (SSet.const_comp r i).trans (congrArg (SSet.const (X := Δ[0])) ha.symm)
  let p := fixedSourceArrowsTarget (printedIndYonedaVertex hκ a)
  let e := (isPullback_fiberFixedSource (q := q) v hv).isoPullback
  let e' := (isPullback_fiberFixedSource (q := j ≫ q) v hv).isoPullback
  let m := ((Over.pullback v).map (arrowFamilyRestriction i q j)).left
  let n := ((Over.pullback p).map (Over.homMk j rfl : Over.mk (j ≫ q) ⟶ Over.mk q)).left
  have he : m ≫ e.hom = e'.hom ≫ n := fiberFixedSource_iso_naturality v hv j
  change simplicialGeometricWeakEquivalences m
  rw [← simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso m e.hom, he,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
  apply (geometric_rightConePullbackBaseInclusion_iff p q).1
  let ev := printedIndEvaluation κ a
  let T := Over.mk pointedSpacesProjection.{u}
  have hz : LeftFibrationCovariantZigzag ((Over.pullback q).obj (Over.mk p))
      ((Over.pullback (q ≫ ev)).obj T) :=
    Relation.EqvGen.trans _ _ _ (zigzag_pullback q (fixedSource_classifiedBy_indEvaluation hκ a))
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp q ev).app T).symm
        (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection))
  have hi := hz.geometric_restriction_iff j
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hi
  exact hi.2 (geometric_pointedBaseInclusion_of_isColimitDiagram _ (isColimitDiagram_printedIndEvaluation hK q hq a))

open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
/-- A pointwise left Kan extension from the essential image of Yoneda carries every
small filtered Ind-colimit to a colimit. Its comma colimits compute the
comparison with dependent sections over the arrow family of the given cone. -/
theorem preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan
    {D : SSet.{u + 1}} [D.Quasicategory] {f : (indObjects A κ : SSet.{u + 1}) ⟶ D}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f) :
    PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ := by
  intro K _ hK q hq
  apply (isColimitDiagram_iff_representableSectionRestriction _).2
  intro y
  let i := (literalRepresentables (A := A) hκ).ι
  let j := simplicialRightConeDiagram.app K
  let T := simplicialRightCone K
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  let z := Over.mk p
  have hz : rightFibrations p := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨L⟩ := nonempty_arrowFamilyCylinderLift i q f z hz
  let π := arrowFamilyTarget i q
  let W := (Over.pullback (q ≫ f)).obj z
  let Z := arrowComparisonTarget i q f z
  let m := L.comparison i q f z
  have hm : RightFibrationPointwiseEquivalence m := by
    apply L.pointwiseEquivalence i q f
    intro v
    let x := SSet.yonedaEquiv (v ≫ q)
    have aux (z : (Δ[0] : SSet.{u + 1}) ⟶ Ind) (hz : z = SSet.const x) :
        IsColimitDiagram (linkEvaluation i z ≫ f) := by
      subst z
      apply (isColimitDiagram_commaToFull_iff hκ (toFullVertexImage_ι (printedIndYoneda A hκ)).symm
        (fullVertexImage_equivalence _ (printedIndYoneda_isFullyFaithful A hκ)).categoricalEquivalences f x).2
      apply (isColimitDiagram_commaToFull_iff hκ (toRepresentables_ι hκ).symm
        (categoricalEquivalences_toRepresentables (A := A) hκ) f x).1
      have hRep (w : (Δ[0] : SSet.{u + 1}) ⟶ Ind) (hw : w = SSet.yonedaEquiv.symm x) :
          IsColimitDiagram (linkEvaluation (representables A hκ).ι w ≫ f) := by
        subst w
        exact hf x
      exact hRep _ (SSet.yonedaEquiv_symm_zero x).symm
    exact aux _ ((Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero x))
  have hW : rightFibrations W.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hz
  have hZ : rightFibrations Z.hom := rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hz
  have hDep := rightFibrations_dependentProduct_of_smooth π (isSmooth_arrowFamilyTarget i q) hZ
  have hSec := ((rightFibrationPointwiseEquivalence_tfae m hW hDep).out 1 3).1 hm
  let k : Over.mk j ⟶ Over.mk (𝟙 T) := Over.homMk j (Category.comp_id _)
  let : Mono j := mono_simplicialJoinInl K (Δ[0] : SSet.{u + 1})
  have hR := geometric_dependentSectionBase_of_contravariant i q j (i ≫ f) z hz
    (contravariant_indYonedaArrowFamilyRestriction hκ hK q hq)
  have hW' := (geometric_sectionRestriction_iff_dependentProduct π Z W m hSec k).2 hR
  have hP := (geometric_sectionRestriction_iff_baseChange (q ≫ f) k z).1 hW'
  let σ := sectionSpaceRestriction j p (q ≫ f)
  let : (sectionSpace p (q ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hz (q ≫ f)
  let : (sectionSpace p (j ≫ q ≫ f)).KanComplex := sectionSpace_kanComplex_of_rightFibration p hz (j ≫ q ≫ f)
  change HasSimplicialHomotopyInverse σ
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan σ).1
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map σ).1
  change simplicialGeometricWeakEquivalences (sectionSpaceRestriction j p (𝟙 T ≫ q ≫ f) ≫
    eqToHom _) at hP
  rw [simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso] at hP
  exact (congrArg (fun w : T ⟶ D ↦ simplicialGeometricWeakEquivalences
    (sectionSpaceRestriction j p w)) (Category.id_comp (q ≫ f))).mp hP

/-- The literal Ind-category admits small `κ`-filtered colimits. -/
theorem admitsSmallKappaFilteredColimits_indObjects (A : SSet.{u}) [A.Quasicategory]
    (κ : Cardinal.{v}) : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects A κ : SSet.{u + 1}) κ := by
  intro K _ hK d
  obtain ⟨a, ha, _⟩ := exists_ambientColimit_lift hK d
  let c := simplicialUndercategoryVertexEquiv d a
  exact ⟨c.val, c.property, (isInfinityColimit_iff_isColimitDiagram d a).1 ha⟩

/-- **HTT Lemma 5.3.5.8(1).** Strict extension from the full essential image of Yoneda using
the small filtered presentations of the objects of Ind. -/
theorem exists_isPointwiseLeftKan
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f₀ : (representables A hκ : SSet.{u + 1}) ⟶ D) :
    ∃ f : (indObjects A κ : SSet.{u + 1}) ⟶ D, (representables A hκ).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f := by
  let B := (indObjects A κ : SSet.{u + 1})
  let P := representativeVertices A hκ
  let i := (representables A hκ).ι
  let p := terminal.from D
  let G := terminal.from B
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  obtain ⟨s, hs, himage⟩ := exists_pointwiseKanExtensionSection P p G
    (categoricalFibrations_terminal D) (hasPointwiseExtensions hκ hD)
  let f₀' : {f : (representables A hκ : SSet.{u + 1}) ⟶ D // f ≫ p = i ≫ G} :=
    ⟨f₀, terminalIsTerminal.hom_ext _ _⟩
  let x := (strictSectionVertexEquiv p (i ≫ G)).symm f₀'
  let y := s.app (op ⦋0⦌) x
  let f := (strictSectionVertexEquiv p G y).val
  have hy : pointwiseExtensionObjects P p G (SSet.HomotopyCategory.mk y) := by
    rw [← himage]
    exact ⟨SSet.HomotopyCategory.mk x, ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk s x)⟩⟩
  have hf := (mem_pointwiseExtensions_vertex P p G y).1 ((mem_fullSubcategory_obj_zero _ _).2 hy)
  have hr : (sectionSpaceRestriction i p G).app (op ⦋0⦌) y = x :=
    ConcreteCategory.congr_hom (congr_app hs _) x
  refine ⟨f, ?_, fun z ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (hf.pointwise z)⟩
  rw [← strictSectionVertexEquiv_restriction p G i y, hr]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ f₀')

/-- **HTT Lemma 5.3.5.8(2).** A functor out of Ind is a pointwise left Kan
extension of its restriction to the full essential image of Yoneda exactly when it is continuous. -/
theorem isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects A κ : SSet.{u + 1}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f ↔
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ :=
  ⟨preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan hκ,
    isPointwiseLeftKan_of_preserves hκ⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.3.5.10.** Restriction along the original Yoneda
corestriction gives an equivalence from continuous Ind-functors to functors
out of the original small quasicategory. -/
theorem categoricalEquivalences_yonedaRestriction
    {D : SSet.{u + 1}} [D.Quasicategory] (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    SSet.categoricalEquivalences (yonedaRestriction A hκ D) := by
  let B := (indObjects A κ : SSet.{u + 1})
  let P := representativeVertices A hκ
  let T := (⊤_ SSet.{u + 1})
  let p : D ⟶ T := terminal.from D
  let G : B ⟶ T := terminal.from B
  let i := (representables A hκ).ι
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) G
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := D) (i ≫ G)
  let L := continuousFunctors A κ D
  let W := pointwiseExtensions P p G
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p := categoricalFibrations_terminal D
  have hObj (x : (sectionSpace p G) _⦋0⦌) :
      x ∈ W.obj (op ⦋0⦌) ↔ e.hom.app (op ⦋0⦌) x ∈ L.obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex]
    change _ ↔ _ ∈ (fullSubcategory _ _).obj _
    rw [mem_fullSubcategory_obj_zero]
    have hρ : e.hom.app (op ⦋0⦌) x =
        functionSpaceVertexEquiv B D (strictSectionVertexEquiv p G x).val :=
      (strictSectionVertex_projection p G x).symm
    change _ ↔ PreservesSmallKappaFilteredColimits.{u + 1, v, u}
      ((functionSpaceVertexEquiv B D).symm (e.hom.app (op ⦋0⦌) x)) κ
    rw [hρ, Equiv.symm_apply_apply]
    have hKan := isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits
      hκ (strictSectionVertexEquiv p G x).val
    exact ⟨fun hx ↦ hKan.1 fun z ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (hx.pointwise z),
      fun hx ↦ ⟨rfl, (strictSectionVertexEquiv p G x).property, fun z ↦
        (FullInclusionKanExtension.absolute_iff_relative _).2 (hKan.2 hx z)⟩⟩
  have hTo : SSet.Subcomplex.range (L.ι ≫ e.inv) ≤ W := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    apply (mem_fullSubcategory_obj_zero _ _).1
    apply (hObj _).2
    change e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) x.val) ∈ L.obj (op ⦋0⦌)
    simpa only [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app,
      ConcreteCategory.id_apply] using x.property
  have hFrom : SSet.Subcomplex.range (W.ι ≫ e.hom) ≤ L := by
    apply range_le_fullSubcategory_of_vertices
    intro x
    exact (mem_fullSubcategory_obj_zero _ (e.hom.app (op ⦋0⦌) x.val)).1 ((hObj x.val).1 x.property)
  let E : (L : SSet.{u + 1}) ≅ (W : SSet.{u + 1}) := {
    hom := SSet.Subcomplex.lift (L.ι ≫ e.inv) hTo
    inv := SSet.Subcomplex.lift (W.ι ≫ e.hom) hFrom
    hom_inv_id := (cancel_mono L.ι).1 (by
      simp only [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Iso.inv_hom_id, Category.comp_id, Category.id_comp])
    inv_hom_id := (cancel_mono W.ι).1 (by
      simp only [Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc,
        Iso.hom_inv_id, Category.comp_id, Category.id_comp]) }
  have hE : E.hom ≫ W.ι = L.ι ≫ e.inv := SSet.Subcomplex.lift_ι _ hTo
  let r := pointwiseRestriction P p G
  let Z := commaColimitDiagramsIso P p G (hasPointwiseExtensions hκ hD)
  let j := toRepresentables (A := A) hκ
  have hpre : SSet.categoricalEquivalences ((pre j).app D) :=
    (SSet.categoricalEquivalences_iff_pre j).1
      (categoricalEquivalences_toRepresentables (A := A) hκ) D
  have hr : r ≫ Z.hom = W.ι ≫ sectionSpaceRestriction i p G := pointwiseRestriction_ι P p G
  have hre : sectionSpaceRestriction i p G ≫ e₀.hom = e.hom ≫ (pre i).app D :=
    pullback.lift_fst _ _ _
  have hRestriction : yonedaRestriction A hκ D = E.hom ≫ r ≫ Z.hom ≫ e₀.hom ≫ (pre j).app D := by
    change L.ι ≫ (pre (printedIndYoneda A hκ)).app D = _
    rw [← Category.assoc r, hr, Category.assoc W.ι, ← Category.assoc (sectionSpaceRestriction i p G),
      hre, ← Category.assoc E.hom, hE]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← NatTrans.comp_app, ← pre_map, toRepresentables_ι]
  rw [hRestriction]
  let : IsIso E.hom := ⟨⟨E.inv, E.hom_inv_id, E.inv_hom_id⟩⟩
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso E.hom)
  apply SSet.categoricalEquivalences.comp_mem
  · have hrTrivial := trivialKanFibrations_pointwiseRestriction P p G hp
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrTrivial
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hrTrivial
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso Z.hom)
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso e₀.hom) hpre

end
end HigherToposTheory.IndUniversalProperty
