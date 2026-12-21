module

public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter4.PointwiseKanExtensionSection
public import HigherToposTheory.Chapter5.ColimitArrowFamilyRecognition
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter4.FullInclusionKanExtension
import HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import all HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter4.PointwiseKanExtensionExistence
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Colimit preservation and the printed representable inclusion

[HTT §5.1.5, printed pp. 324–327](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=342)
uses the full subcategory on small-colimit-preserving functors.
Restriction is composition with the actual printed Yoneda map.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (cocartesianFibrations_of_isTerminal
  rightFibrations sectionSpace sectionSpaceRestriction)
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace HigherToposTheory

namespace PresheafUniversalProperty

noncomputable section

open PointwiseKanExtension

/-- The small colimit hypothesis uses indexing simplicial sets that are
degreewise small in the original space universe. -/
@[expose] def AdmitsSmallColimits (C : SSet.{u+1}) : Prop :=
  ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (d : K ⟶ C),
    ∃ q : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ q = d ∧ IsColimitDiagram q

/-- Preservation of small colimits tests the specified cones, retaining
their original vertices and maps. -/
@[expose] def PreservesSmallColimits {B C : SSet.{u+1}} (f : B ⟶ C) : Prop :=
  ∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ B),
    IsColimitDiagram q → IsColimitDiagram (q ≫ f)

/-- **HTT Notation 5.1.5.1.** The full subcategory of small-colimit-preserving
functors out of the printed presheaf quasicategory. -/
def colimitPreservingFunctors (A : SSet.{u}) (C : SSet.{u+1}) :
    ((ihom (printedPresheaves A)).obj C).Subcomplex :=
  fullSubcategory _ (fun v ↦ PreservesSmallColimits
    ((functionSpaceVertexEquiv (printedPresheaves A) C).symm (SSet.HomotopyCategory.objEquiv v)))

/-- Composition with the literal printed Yoneda embedding, on the indicated
full subcategory of the original functor quasicategory. -/
def yonedaRestriction (A : SSet.{u}) (C : SSet.{u+1}) :
    (colimitPreservingFunctors A C : SSet.{u+1}) ⟶
      (ihom ((SSet.uliftFunctor.{u+1,u}).obj A)).obj C :=
  (colimitPreservingFunctors A C).ι ≫ (pre (printedYonedaEmbedding A)).app C

/-- Restriction is the full-subcategory inclusion followed by precomposition
with the original printed Yoneda map. -/
theorem yonedaRestriction_eq (A : SSet.{u}) (C : SSet.{u+1}) :
    yonedaRestriction A C =
      (colimitPreservingFunctors A C).ι ≫ (pre (printedYonedaEmbedding A)).app C := by
  unfold yonedaRestriction
  rfl


private theorem colimitDiagram_terminal_iff {K C : SSet.{u+1}}
    (q : simplicialRightCone K ⟶ C) :
    IsColimitDiagram q ↔ trivialKanFibrations
      (simplicialUndercategoryRelativeComparison (simplicialRightConeDiagram.app K) q
        (terminal.from C)) := by
  exact (isRelativeColimitDiagram_terminal_iff q).symm

private theorem exists_colimit_of_small_cofinal {K C : SSet.{u+1}} [C.Quasicategory]
    (hC : AdmitsSmallColimits C) {L : SSet.{u+1}} [FunctorToTypes.Small.{u} L]
    (i : L ⟶ K) (hi : IsCofinal i) (g : K ⟶ C) :
    ∃ q : simplicialRightCone K ⟶ C, simplicialRightConeDiagram.app K ≫ q = g ∧
      IsColimitDiagram q := by
  let T := (⊤_ SSet.{u+1})
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  let p := terminal.from C
  have hp : IsCocartesianFibration p := (isCocartesianFibration_iff_shared p).2
    (cocartesianFibrations_of_isTerminal p terminalIsTerminal)
  obtain ⟨s, hs, hColim⟩ := hC (i ≫ g)
  obtain ⟨q, hq, _, hqColim⟩ := exists_relativeColimit_of_isCofinal_of_isCocartesianFibration
    p hp hi g (terminal.from _) (terminalIsTerminal.hom_ext _ _)
    ⟨s, hs, terminalIsTerminal.hom_ext _ _, (colimitDiagram_terminal_iff s).1 hColim⟩
  exact ⟨q, hq, (colimitDiagram_terminal_iff q).2 hqColim⟩

/-- **HTT Lemma 5.1.5.5(2).** A functor on the actual full subcategory of
representables has a pointwise left Kan extension when the target has
small colimits. Each comma colimit is computed via the original small slice. -/
theorem hasPointwiseExtensions_printedYonedaRepresentables (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] (hC : AdmitsSmallColimits C) :
    HasPointwiseExtensions (printedYonedaRepresentativeVertices A) (terminal.from C)
      (terminal.from (printedPresheaves A)) := by
  let P := printedYonedaRepresentativeVertices A
  let p := terminal.from C
  let G := terminal.from (printedPresheaves A)
  let : (⊤_ SSet.{u+1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p terminalIsTerminal)).quasicategoryIsofibrations
  intro f hf
  apply (exists_pointwiseRelativeLeftKanExtension_iff P f p G hp hf).2
  intro X
  have aux (v : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A) (hv : v = SSet.const X) :
      ∃ q : simplicialRightCone (relativeLink (printedYonedaRepresentables A).ι v) ⟶ C,
        simplicialRightConeDiagram.app (relativeLink (printedYonedaRepresentables A).ι v) ≫ q =
          linkProjection (printedYonedaRepresentables A).ι v ≫ f ∧ IsColimitDiagram q := by
    subst v
    let := printedYonedaDensityIndex_degreewiseSmall A X
    have hm := categoricalEquivalences_printedYonedaDensityToRepresentables_any A X
    have hi := isCofinal_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm)
    exact exists_colimit_of_small_cofinal hC _ hi _
  obtain ⟨q, hq, hqColim⟩ := aux _ (SSet.yonedaEquiv_symm_zero X)
  exact ⟨q, hq, terminalIsTerminal.hom_ext _ _,
    (FullInclusionKanExtension.absolute_iff_relative q).2 hqColim⟩

/-- The colimit-preserving direction of **HTT Lemma 5.1.5.5(1)**.
Each defining comma cone is transported from the original small Yoneda
slice where colimit preservation applies. -/
theorem isPointwiseLeftKan_of_preservesSmallColimits (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] {f : printedPresheaves A ⟶ C} (hf : PreservesSmallColimits f) :
    FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f := by
  intro X
  let K := printedYonedaDensityIndex A X
  let m := printedYonedaDensityToRepresentables A X
  let c := printedYonedaRepresentableCone A X
  let := printedYonedaDensityIndex_degreewiseSmall A X
  have hcol := hf (printedYonedaDensityCone A X) (isColimitDiagram_printedYonedaDensityCone A X)
  have hm := isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    _ (categoricalEquivalences_printedYonedaDensityToRepresentables_any A X))
  have hc : IsColimitDiagram (c ≫ f) := by
    apply (isColimitDiagram_restrict_iff hm _).2
    change IsColimitDiagram (simplicialRightConeFunctor.map m ≫ c ≫ f)
    have hcone : simplicialRightConeFunctor.map m ≫ c ≫ f = printedYonedaDensityCone A X ≫ f :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ f) (printedYonedaDensityToRepresentables_evaluation A X))
    exact (congrArg (fun q : simplicialRightCone K ⟶ C ↦ IsColimitDiagram q) hcone).mpr hcol
  have aux (v : (Δ[0] : SSet.{u+1}) ⟶ printedPresheaves A) (hv : v = SSet.const X) :
      IsColimitDiagram (linkEvaluation (printedYonedaRepresentables A).ι v ≫ f) := by
    subst v
    exact hc
  exact aux _ (SSet.yonedaEquiv_symm_zero X)


/-- Precomposition with the given map is a categorical equivalence on a
full functor subcategory defined by the pointwise left Kan condition along
its full vertex image. -/
theorem categoricalEquivalences_restriction_of_pointwiseLeftKan
    {S B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    (y : S ⟶ B) (hy : categoricalEquivalences (toFullVertexImage y))
    (Q : (B ⟶ C) → Prop)
    (hQ : ∀ f, FullInclusionKanExtension.IsPointwiseLeftKan
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (y.app (op ⦋0⦌))) f ↔ Q f)
    (hext : HasPointwiseExtensions
      (fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (y.app (op ⦋0⦌)))
      (terminal.from C) (terminal.from B)) :
    categoricalEquivalences ((fullSubcategory ((ihom B).obj C) (fun x ↦ Q
      ((functionSpaceVertexEquiv B C).symm (SSet.HomotopyCategory.objEquiv x)))).ι ≫ (pre y).app C) := by
  let P : ObjectProperty B.HomotopyCategory :=
    fun x ↦ SSet.HomotopyCategory.objEquiv x ∈ Set.range (y.app (op ⦋0⦌))
  let T := (⊤_ SSet.{v})
  let p : C ⟶ T := terminal.from C
  let G : B ⟶ T := terminal.from B
  let i := (fullSubcategory B P).ι
  let e := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) G
  let e₀ := FullInclusionKanExtension.terminalSectionSpaceIso (D := C) (i ≫ G)
  let L := fullSubcategory ((ihom B).obj C) (fun x ↦ Q
    ((functionSpaceVertexEquiv B C).symm (SSet.HomotopyCategory.objEquiv x)))
  let W := pointwiseExtensions P p G
  let : T.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩
  have hp : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations
      ((isCocartesianFibration_iff_shared p).2
        (cocartesianFibrations_of_isTerminal p terminalIsTerminal)).quasicategoryIsofibrations
  have hObj (x : (sectionSpace p G) _⦋0⦌) :
      x ∈ W.obj (op ⦋0⦌) ↔ e.hom.app (op ⦋0⦌) x ∈ L.obj (op ⦋0⦌) := by
    rw [mem_pointwiseExtensions_vertex]
    change _ ↔ _ ∈ (fullSubcategory _ _).obj _
    rw [mem_fullSubcategory_obj_zero]
    have hρ : e.hom.app (op ⦋0⦌) x =
        functionSpaceVertexEquiv B C (strictSectionVertexEquiv p G x).val :=
      (strictSectionVertex_projection p G x).symm
    change _ ↔ Q ((functionSpaceVertexEquiv B C).symm (e.hom.app (op ⦋0⦌) x))
    rw [hρ, Equiv.symm_apply_apply]
    constructor
    · intro h
      apply (hQ _).1
      intro z
      exact (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise z)
    · intro h
      refine ⟨rfl, (strictSectionVertexEquiv p G x).property, fun z ↦ ?_⟩
      exact (FullInclusionKanExtension.absolute_iff_relative _).2
        ((hQ _).2 h z)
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
    exact (mem_fullSubcategory_obj_zero _ (e.hom.app (op ⦋0⦌) x.val)).1
      ((hObj x.val).1 x.property)
  let E : (L : SSet.{v}) ≅ (W : SSet.{v}) := {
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
  let Z := commaColimitDiagramsIso P p G hext
  let j := toFullVertexImage y
  have hpre : SSet.categoricalEquivalences ((pre j).app C) :=
    (SSet.categoricalEquivalences_iff_pre j).1 hy C
  have hr : r ≫ Z.hom = W.ι ≫ sectionSpaceRestriction i p G :=
    pointwiseRestriction_ι P p G
  have hre : sectionSpaceRestriction i p G ≫ e₀.hom = e.hom ≫ (pre i).app C :=
    pullback.lift_fst _ _ _
  have h : L.ι ≫ (pre y).app C = E.hom ≫ r ≫ Z.hom ≫ e₀.hom ≫ (pre j).app C := by
    rw [← Category.assoc r, hr, Category.assoc W.ι, ← Category.assoc (sectionSpaceRestriction i p G),
      hre, ← Category.assoc E.hom, hE]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← NatTrans.comp_app, ← pre_map, toFullVertexImage_ι]
  change SSet.categoricalEquivalences (L.ι ≫ (pre y).app C)
  rw [h]
  let : IsIso E.hom := ⟨⟨E.inv, E.hom_inv_id, E.inv_hom_id⟩⟩
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
  apply SSet.categoricalEquivalences.comp_mem
  · have hrtriv := trivialKanFibrations_pointwiseRestriction P p G hp
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hrtriv
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hrtriv
  apply SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _) hpre


private theorem restriction_equivalence_of_leftKan_preservation (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] (hC : AdmitsSmallColimits C)
    (hPres : ∀ {f : printedPresheaves A ⟶ C},
      FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f →
        PreservesSmallColimits f) :
    SSet.categoricalEquivalences (yonedaRestriction A C) := by
  exact categoricalEquivalences_restriction_of_pointwiseLeftKan (printedYonedaEmbedding A)
    (fullVertexImage_equivalence _ (printedYonedaEmbedding_isFullyFaithful A)).categoricalEquivalences
    PreservesSmallColimits (fun _ ↦ ⟨hPres, isPointwiseLeftKan_of_preservesSmallColimits A⟩)
    (hasPointwiseExtensions_printedYonedaRepresentables A hC)

/-- The left Kan extension direction of **HTT Lemma 5.1.5.5(1)**. The actual
arrow family over the cone and the original representables computes the
section comparison for every target vertex. -/
theorem preservesSmallColimits_of_isPointwiseLeftKan (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] {f : printedPresheaves A ⟶ C}
    (hf : FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f) :
    PreservesSmallColimits f := by
  intro K inst q hq
  apply PresheafArrowColimit.isColimitDiagram_of_printedArrowFamilySectionComparisons q hq f
  intro y
  let i := (printedYonedaRepresentables A).ι
  let p := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ C)
  let z := Over.mk p
  have hz : rightFibrations z.hom := (isRightFibration_iff_rightFibrations p).1
    (isRightFibration_simplicialOvercategoryProjection _)
  obtain ⟨L⟩ := PresheafArrowColimit.nonempty_arrowFamilyCylinderLift i q f z hz
  refine ⟨L.comparison i q f z, L.pointwiseEquivalence i q f ?_⟩
  intro v
  have h := hf (SSet.yonedaEquiv (v ≫ q))
  change IsColimitDiagram (linkEvaluation i (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (v ≫ q))) ≫ f) at h
  rwa [Equiv.symm_apply_apply] at h

/-- **HTT Lemma 5.1.5.5(1).** Pointwise left Kan extension along the original
full inclusion of representables is equivalent to preserving small colimits. -/
theorem isPointwiseLeftKan_iff_preservesSmallColimits (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] (f : printedPresheaves A ⟶ C) :
    FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f ↔
      PreservesSmallColimits f :=
  ⟨preservesSmallColimits_of_isPointwiseLeftKan A, isPointwiseLeftKan_of_preservesSmallColimits A⟩

/-- **HTT Lemma 5.1.5.5(2).** An actual diagram on the full subcategory of
representables extends strictly to a pointwise left Kan extension. -/
theorem exists_isPointwiseLeftKan_printedYonedaRepresentables (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] (hC : AdmitsSmallColimits C)
    (f₀ : (printedYonedaRepresentables A : SSet.{u+1}) ⟶ C) :
    ∃ f : printedPresheaves A ⟶ C, (printedYonedaRepresentables A).ι ≫ f = f₀ ∧
      FullInclusionKanExtension.IsPointwiseLeftKan (printedYonedaRepresentativeVertices A) f := by
  obtain ⟨f, h⟩ := hasPointwiseExtensions_printedYonedaRepresentables A hC f₀
    (terminalIsTerminal.hom_ext _ _)
  exact ⟨f, h.prefix_eq, fun x ↦ (FullInclusionKanExtension.absolute_iff_relative _).1 (h.pointwise x)⟩

/-- **HTT Theorem 5.1.5.6.** For every small simplicial set, composition
with its original printed Yoneda map induces the categorical equivalence
from small-colimit-preserving functors out of its presheaf category. -/
theorem categoricalEquivalences_yonedaRestriction (A : SSet.{u}) {C : SSet.{u+1}}
    [C.Quasicategory] (hC : AdmitsSmallColimits C) :
    categoricalEquivalences (yonedaRestriction A C) :=
  restriction_equivalence_of_leftKan_preservation A hC (preservesSmallColimits_of_isPointwiseLeftKan A)

end
end PresheafUniversalProperty
end HigherToposTheory
end
