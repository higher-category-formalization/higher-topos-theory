module

import all HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.IndFreeCocompletion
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

private theorem categoricalFibrations_terminal (D : SSet.{u}) [D.Quasicategory] :
    SSet.categoricalFibrations (terminal.from D) := by
  let : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  exact SSet.categoricalFibrations_of_quasicategoryIsofibrations
    ((isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isTerminal (terminal.from D) terminalIsTerminal)).quasicategoryIsofibrations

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

/-- The literal Ind-category admits small `κ`-filtered colimits. -/
theorem admitsSmallKappaFilteredColimits_indObjects (A : SSet.{u}) [A.Quasicategory]
    (κ : Cardinal.{v}) : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects A κ : SSet.{u + 1}) κ := by
  intro K _ hK d
  obtain ⟨a, ha, _⟩ := exists_ambientColimit_lift hK d
  let c := simplicialUndercategoryVertexEquiv d a
  exact ⟨c.val, c.property, (isInfinityColimit_iff_isColimitDiagram d a).1 ha⟩

/-- Preservation of the small `κ`-filtered colimit cones is Book `main`'s `κ`-continuity once the
source has small `κ`-filtered colimits and the target is a quasicategory. -/
theorem preservesSmallKappaFilteredColimits_iff_isSmallKappaContinuous {X D : SSet.{u + 1}}
    [D.Quasicategory] (hX : HasSmallKappaFilteredColimits.{u + 1, v, u} X κ) (g : X ⟶ D) :
    PreservesSmallKappaFilteredColimits.{u + 1, v, u} g κ ↔
      IsSmallKappaContinuous.{u + 1, v, u} g κ :=
  ⟨fun h ↦ ⟨hX, inferInstance, fun hK c hc ↦ h hK c hc⟩,
    fun h _ _ hK c hc ↦ h.preserves_colimit hK c hc⟩

/-- Preservation of the small `κ`-filtered colimit cones is preservation of the colimits indexed by
Book `main`'s `smallFilteredShapes`. -/
theorem preservesSmallKappaFilteredColimits_iff_preservesColimitsIndexedBy {X D : SSet.{u + 1}}
    [D.Quasicategory] (hX : HasSmallKappaFilteredColimits.{u + 1, v, u} X κ) (g : X ⟶ D) :
    PreservesSmallKappaFilteredColimits.{u + 1, v, u} g κ ↔
      PreservesColimitsIndexedBy (smallFilteredShapes.{u, u + 1, v} κ) g :=
  (preservesSmallKappaFilteredColimits_iff_isSmallKappaContinuous hX g).trans
    (preservesColimitsIndexedBy_smallFilteredShapes_iff hX g).symm

/-- The continuous functor subcategory is Book `main`'s subcategory of functors preserving the
colimits indexed by the small `κ`-filtered simplicial sets. -/
theorem continuousFunctors_eq_functorsPreservingColimits (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (D : SSet.{u + 1}) [D.Quasicategory] :
    continuousFunctors A κ D = functorsPreservingColimits (smallFilteredShapes.{u, u + 1, v} κ)
      (indObjects A κ : SSet.{u + 1}) D := by
  unfold continuousFunctors functorsPreservingColimits
  congr 1
  funext x
  exact propext (preservesSmallKappaFilteredColimits_iff_preservesColimitsIndexedBy
    (hasSmallKappaFilteredColimits_indObjects_indKanExtension A κ hκ) _)

/-- The literal Yoneda corestriction is Book `main`'s `indYonedaEmbedding`. -/
theorem printedIndYoneda_eq_indYonedaEmbedding (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    printedIndYoneda A hκ = indYonedaEmbedding A κ hκ :=
  (cancel_mono (indObjects A κ).ι).1 (by rw [printedIndYoneda_ι, indYonedaEmbedding_ι])

/-- The essential image of Yoneda used here is Book `main`'s `indYonedaEssentialImageVertices`. -/
theorem representativeVertices_eq (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    representativeVertices A hκ = indYonedaEssentialImageVertices A κ hκ := by
  rw [representativeVertices, printedIndYoneda_eq_indYonedaEmbedding]

/-- The full subcategory on the essential image is Book `main`'s `indYonedaEssentialImage`. -/
theorem representables_eq (A : SSet.{u}) [A.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) :
    representables A hκ = indYonedaEssentialImage A κ hκ := by
  rw [representables, representativeVertices_eq]

/-- **HTT Lemma 5.3.5.8(1).** Strict extension from the full essential image of Yoneda, from
Book `main`'s `exists_isPointwiseLeftKan_indYonedaEssentialImage`. -/
theorem exists_isPointwiseLeftKan
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ)
    (f₀ : (representables A hκ : SSet.{u + 1}) ⟶ D) :
    ∃ f : (indObjects A κ : SSet.{u + 1}) ⟶ D, (representables A hκ).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f := by
  revert f₀
  rw [representables_eq, representativeVertices_eq]
  exact exists_isPointwiseLeftKan_indYonedaEssentialImage A hκ
    ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hD)

/-- **HTT Lemma 5.3.5.8(2).** A functor out of Ind is a pointwise left Kan extension of its
restriction to the full essential image of Yoneda exactly when it is continuous, from Book
`main`'s `isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous`. -/
theorem isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits
    {D : SSet.{u + 1}} [D.Quasicategory]
    (f : (indObjects A κ : SSet.{u + 1}) ⟶ D) :
    FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f ↔
      PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ := by
  rw [representativeVertices_eq]
  exact (isPointwiseLeftKan_indYonedaEssentialImage_iff_isSmallKappaContinuous A hκ f).trans
    (preservesSmallKappaFilteredColimits_iff_isSmallKappaContinuous
      (hasSmallKappaFilteredColimits_indObjects_indKanExtension A κ hκ) f).symm

/-- A pointwise left Kan extension from the essential image of Yoneda carries every small
filtered Ind-colimit to a colimit. -/
theorem preservesSmallKappaFilteredColimits_of_isPointwiseLeftKan
    {D : SSet.{u + 1}} [D.Quasicategory] {f : (indObjects A κ : SSet.{u + 1}) ⟶ D}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (representativeVertices A hκ) f) :
    PreservesSmallKappaFilteredColimits.{u + 1, v, u} f κ :=
  (isPointwiseLeftKan_iff_preservesSmallKappaFilteredColimits hκ f).1 hf

/-- **HTT Proposition 5.3.5.10.** Restriction along the original Yoneda corestriction gives an
equivalence from continuous Ind-functors to functors out of the original small quasicategory.
This is Book `main`'s `categoricalEquivalences_kappaContinuous_restriction`, read through
`continuousFunctors_eq_functorsPreservingColimits` and `printedIndYoneda_eq_indYonedaEmbedding`. -/
theorem categoricalEquivalences_yonedaRestriction
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u + 1, v, u} D κ) :
    SSet.categoricalEquivalences (yonedaRestriction A hκ D) := by
  have h := categoricalEquivalences_kappaContinuous_restriction A hκ
    ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hD)
  have transport : ∀ (L L' : ((ihom (indObjects A κ : SSet.{u + 1})).obj D).Subcomplex),
      L = L' → SSet.categoricalEquivalences (L'.ι ≫ (pre (indYonedaEmbedding A κ hκ)).app D) →
        SSet.categoricalEquivalences (L.ι ≫ (pre (indYonedaEmbedding A κ hκ)).app D) := by
    rintro L _ rfl hL
    exact hL
  rw [yonedaRestriction_eq, printedIndYoneda_eq_indYonedaEmbedding]
  exact transport _ _ (continuousFunctors_eq_functorsPreservingColimits A hκ D) h

end
end HigherToposTheory.IndUniversalProperty
