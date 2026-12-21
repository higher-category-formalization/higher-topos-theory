module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter4.RelativeColimits

import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# A section selecting pointwise relative left Kan extensions

[HTT Corollary 4.3.2.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=302)
(printed p. 284) identifies the essential image of a strict section of
restriction. Existence of extensions on every vertex makes the target
of HTT Proposition 4.3.2.15 the entire strict section space.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceRestriction functionSpaceDiagramPoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

noncomputable section

variable {B D E : SSet.{u}}
variable (P : ObjectProperty B.HomotopyCategory) (p : D ⟶ E) (G : B ⟶ E)

/-- Every functor on the full subcategory, over the prescribed base,
admits a pointwise relative left Kan extension over that base. -/
@[expose]
def HasPointwiseExtensions : Prop :=
  ∀ F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D, F₀ ≫ p = (fullSubcategory B P).ι ≫ G →
    ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ p G F

/-- The extension existence hypothesis makes the target of the restricted
map the entire strict section space. -/
theorem commaColimitDiagrams_eq_top (h : HasPointwiseExtensions P p G) :
    commaColimitDiagrams P p G = ⊤ := by
  apply top_unique
  intro d x _
  apply (mem_fullSubcategory_obj (commaColimitObjects P p G) x).2
  intro v
  let F₀ := strictSectionVertexEquiv p ((fullSubcategory B P).ι ≫ G)
    ((sectionSpace p ((fullSubcategory B P).ι ≫ G)).map v.op x)
  obtain ⟨F, hF⟩ := h F₀.val F₀.property
  exact hF.hasRelativeCommaColimits

/-- The comparison with the entire target has the actual full-subcategory
inclusion as its forward map. -/
def commaColimitDiagramsIso (h : HasPointwiseExtensions P p G) :
    (commaColimitDiagrams P p G : SSet.{u}) ≅ sectionSpace p ((fullSubcategory B P).ι ≫ G) where
  hom := (commaColimitDiagrams P p G).ι
  inv := SSet.Subcomplex.lift (𝟙 _) (by rw [commaColimitDiagrams_eq_top P p G h]; exact le_top)
  inv_hom_id := SSet.Subcomplex.lift_ι _ _
  hom_inv_id := (cancel_mono (commaColimitDiagrams P p G).ι).1 (by
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.comp_id, Category.id_comp])

/-- The diagram represented by a strict section vertex is its image under the
first pullback projection, expressed as a vertex of the function space. -/
theorem strictSectionVertex_projection (x : (sectionSpace p G) _⦋0⦌) :
    SSet.functionSpaceVertexEquiv B D (strictSectionVertexEquiv p G x).val =
      (pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint G)).app (op ⦋0⦌) x := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀.{u}
  apply SSet.yonedaEquiv.symm.injective
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (e.inv ≫ curry' (strictSectionVertexEquiv p G x).val ≫ 𝟙 _)) = _
  let proj := pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint G)
  have hx : SSet.yonedaEquiv.symm (proj.app (op ⦋0⦌) x) = SSet.yonedaEquiv.symm x ≫ proj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rw [Equiv.symm_apply_apply, Category.comp_id, hx]
  apply uncurry_injective
  rw [uncurry_natural_left, curry', uncurry_curry]
  change B ◁ e.inv ≫ fst B (𝟙_ SSet.{u}) ≫ (strictSectionVertexEquiv p G x).val = _
  rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  change fst B Δ[0] ≫ pointProdSection B ≫
    uncurry (SSet.yonedaEquiv.symm x ≫ pullback.fst _ _) = _
  rw [← Category.assoc, fst_pointProdSection, Category.id_comp]

/-- Pointwise relative left Kan extensions over the fixed base are closed
under equivalence in the strict section space. This applies HTT
Proposition 4.3.1.5(3) to each actual comma cone. -/
theorem pointwiseExtensionObjects_isClosedUnderIsomorphisms
    [E.Quasicategory] (hp : SSet.categoricalFibrations p) :
    (pointwiseExtensionObjects P p G).IsClosedUnderIsomorphisms := by
  let : SSet.InnerFibration p := ((SSet.quasicategoryIsofibrations_iff p).1
    (SSet.categoricalFibrations_le_quasicategoryIsofibrations p hp)).1
  let : D.Quasicategory := SSet.quasicategory_of_innerFibration p
  constructor
  intro X Y e hX
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      let F := strictSectionVertexEquiv p G x
      let F' := strictSectionVertexEquiv p G y
      change IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F.val) p G F.val at hX
      change IsPointwiseRelativeLeftKanExtension P ((fullSubcategory B P).ι ≫ F'.val) p G F'.val
      refine ⟨rfl, F'.property, fun z ↦ ?_⟩
      let k := linkEvaluation (fullSubcategory B P).ι (SSet.yonedaEquiv.symm z)
      let proj : sectionSpace p G ⟶ (ihom B).obj D := pullback.fst _ _
      let projK := (pre k).app D
      have ex : (proj ≫ projK).app (op ⦋0⦌) x =
          SSet.functionSpaceVertexEquiv _ D (inducedCommaCone P F.val z) := by
        change projK.app (op ⦋0⦌) (proj.app (op ⦋0⦌) x) = _
        rw [← strictSectionVertex_projection p G x, SSet.functionSpaceVertexEquiv_pre]
      have ey : (proj ≫ projK).app (op ⦋0⦌) y =
          SSet.functionSpaceVertexEquiv _ D (inducedCommaCone P F'.val z) := by
        change projK.app (op ⦋0⦌) (proj.app (op ⦋0⦌) y) = _
        rw [← strictSectionVertex_projection p G y, SSet.functionSpaceVertexEquiv_pre]
      have eCone := (SSet.mapHomotopyCategory (proj ≫ projK)).mapIso e
      change SSet.HomotopyCategory.mk ((proj ≫ projK).app (op ⦋0⦌) x) ≅
        SSet.HomotopyCategory.mk ((proj ≫ projK).app (op ⦋0⦌) y) at eCone
      rw [ex, ey] at eCone
      have hRel := HigherToposTheory.isRelativeColimitDiagram_iff_of_homotopyIso p eCone
      have hF := hX.pointwise z
      rw [isRelativeColimitDiagram_iff_rlp, ← HigherToposTheory.isRelativeColimitDiagram_iff_shared] at hF ⊢
      exact hRel.1 hF

/-- The essential image of a strict section of pointwise restriction, when
that restriction is a trivial Kan fibration onto the entire source space. -/
theorem pointwiseExtensionSection_essImage
    [E.Quasicategory] (hp : SSet.categoricalFibrations p)
    (s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶
      (pointwiseExtensions P p G : SSet.{u}))
    (hs : s ≫ (pointwiseExtensions P p G).ι ≫
      sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _)
    (hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((pointwiseExtensions P p G).ι ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G)) :
    (SSet.mapHomotopyCategory (s ≫ (pointwiseExtensions P p G).ι)).essImage =
      pointwiseExtensionObjects P p G := by
  let X := (pointwiseExtensions P p G : SSet.{u})
  let i := (pointwiseExtensions P p G).ι
  let r := i ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G
  have hq : (r ≫ s) ≫ r = r := by
    rw [Category.assoc, show s ≫ r = 𝟙 _ from hs, Category.comp_id]
  obtain ⟨H, h₀, h₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    hrlp hq (Category.id_comp r)
  let α := curry ((β_ X SSet.coherentIso.{u}).inv ≫ H)
  have hα₀ : α ≫ SSet.coherentIsoEvaluation X SSet.coherentIso.x₀ = r ≫ s := by
    rw [SSet.comp_coherentIsoEvaluation, uncurry_curry, Iso.hom_inv_id_assoc, h₀]
  have hα₁ : α ≫ SSet.coherentIsoEvaluation X SSet.coherentIso.x₁ = 𝟙 X := by
    rw [SSet.comp_coherentIsoEvaluation, uncurry_curry, Iso.hom_inv_id_assoc, h₁]
  have Hiso := SSet.hoFunctorMapIsoOfCoherentHomotopy α hα₀ hα₁
  let : (pointwiseExtensionObjects P p G).IsClosedUnderIsomorphisms :=
    pointwiseExtensionObjects_isClosedUnderIsomorphisms P p G hp
  ext Z
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    apply (pointwiseExtensionObjects P p G).prop_of_iso e
    induction Y using SSet.HomotopyCategory.rec with
    | mk y =>
      change pointwiseExtensionObjects P p G
        (SSet.HomotopyCategory.mk ((s ≫ i).app (op ⦋0⦌) y))
      exact (mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P p G) _).1
        (s.app (op ⦋0⦌) y).property
  · intro hZ
    induction Z using SSet.HomotopyCategory.rec with
    | mk z =>
      let x : X _⦋0⦌ := ⟨z, (mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P p G) _).2 hZ⟩
      let y := r.app (op ⦋0⦌) x
      refine ⟨SSet.HomotopyCategory.mk y, ⟨?_⟩⟩
      exact (SSet.mapHomotopyCategory i).mapIso (Hiso.app (SSet.HomotopyCategory.mk x))


/-- A trivial Kan fibration on the full subcategories induces a strict
section with the pointwise relative extensions as its essential image. -/
theorem exists_pointwiseKanExtensionSection_of_trivialKanFibrations
    [E.Quasicategory] (hp : SSet.categoricalFibrations p) (h : HasPointwiseExtensions P p G)
    (htriv : trivialKanFibrations (pointwiseRestriction P p G)) :
    ∃ s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G,
      s ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _ ∧
      (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G := by
  let X := (pointwiseExtensions P p G : SSet.{u})
  let W := sectionSpace p ((fullSubcategory B P).ι ≫ G)
  let i := (pointwiseExtensions P p G).ι
  let r := pointwiseRestriction P p G ≫ (commaColimitDiagramsIso P p G h).hom
  have hr : r = i ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G :=
    pointwiseRestriction_ι P p G
  have hrTriv : trivialKanFibrations r :=
    trivialKanFibrations.comp_mem _ _ htriv (trivialKanFibrations.of_isIso _)
  have hrlp : (MorphismProperty.monomorphisms SSet.{u}).rlp r := by
    rwa [SSet.rlp_monomorphisms]
  obtain ⟨s, _, hs, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms hrlp
  have hs' : s ≫ i ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 W := by
    rw [← hr, hs]
  have hri : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (i ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G) := hr ▸ hrlp
  exact ⟨s ≫ i, by rwa [Category.assoc], pointwiseExtensionSection_essImage P p G hp s hs' hri⟩

/-- **HTT Corollary 4.3.2.16.** If every functor on the full subcategory
admits a relative left Kan extension over the prescribed base, the strict
restriction has a section whose essential image consists exactly of the
pointwise relative left Kan extensions. -/
theorem exists_pointwiseKanExtensionSection [B.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (hp : SSet.categoricalFibrations p) (h : HasPointwiseExtensions P p G) :
    ∃ s : sectionSpace p ((fullSubcategory B P).ι ≫ G) ⟶ sectionSpace p G,
      s ≫ sectionSpaceRestriction (fullSubcategory B P).ι p G = 𝟙 _ ∧
      (SSet.mapHomotopyCategory s).essImage = pointwiseExtensionObjects P p G :=
  exists_pointwiseKanExtensionSection_of_trivialKanFibrations P p G hp h
    (trivialKanFibrations_pointwiseRestriction P p G hp)

end

end HigherToposTheory.PointwiseKanExtension
