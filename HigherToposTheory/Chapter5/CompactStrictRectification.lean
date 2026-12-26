module

public import HigherToposTheory.Chapter5.CompactEssentiallySmall
public import HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
public import HigherToposTheory.Chapter4.BifibrantDiagramNerves
import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import HigherToposTheory.Chapter4.CatInfinityModelDiagramTransfer
import HigherToposTheory.Chapter4.CombinatorialModelNerveLimits
import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import HigherToposTheory.Chapter4.ProjectiveReplacementColimitRecognition
import HigherToposTheory.Chapter4.ModelCategorySmallDiagramReduction
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.MarkedFilteredModel
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CorepresentedGenerators
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.SiftedCorepresentables
import HigherToposTheory.Chapter6.StronglySaturatedReflections
import HigherToposTheory.Chapter6.LocalModelStructure.InjectivePresheafComparison

/-!
# Rectifying the compactness test in `Cat∞`

The proof of (3) ⇒ (5) of
[HTT Proposition 5.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=438)
(April 2017, printed p. 420) first replaces a κ-filtered diagram in `Cat∞` by a
diagram indexed by a κ-directed poset, and then by a strict diagram of fibrant
marked simplicial sets. It then has to show that the functor corepresented by
`C` preserves the colimit of this strict diagram.

This file carries out the two reductions. In the absolute marked model of
`Cat∞`, an object is κ-compact as soon as its corepresented functor carries the
coherent nerve of every strict colimit cone of a pointwise bifibrant diagram,
indexed by a κ-directed poset, to a colimit diagram of spaces
(`isKappaCompactObject_of_strictFilteredCompactTest`).

The printed proof rectifies with Proposition 4.2.4.4, which fails as stated.
Here the rectification is the corrected strict comparison of diagrams on
ordinary small categories
(`OriginalOrdinaryStrictModelComparison.projectiveOfSimplicialModel`). The strict cone is a
colimit diagram by Theorem 4.2.4.1 in the form `projectiveColimitNerveTest`.
Uniqueness of colimit diagrams up to homotopy then transfers the test from the
strict cone to the given one.

The module uses `import all` for the absolute marked model of `Cat∞`. The vertex of the coherent
nerve of the model attached to a quasicategory is identified with the image of the corresponding
vertex of `Cat∞` under the comparison isomorphism, and that identification unfolds the private
construction of the comparison.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet CatInfinityMarkedModel

namespace CompactStrictRectification

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem compactTestCone_reindex {J K C : SSet.{u}} (f : J ⟶ K)
    (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    compactTestCone x (simplicialRightConeFunctor.map f ≫ c) =
      simplicialRightConeFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map f) ≫
        compactTestCone x c := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h : L.map (simplicialRightConeFunctor.map f) ≫ (uliftJoinStdIso.{u,u + 1} K ⦋0⦌).hom =
      (uliftJoinStdIso.{u,u + 1} J ⦋0⦌).hom ≫ simplicialRightConeFunctor.map (L.map f) := by
    change L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ _ = _ ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (L.map f ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))
    simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom]
    have hj := uliftJoinIso_naturality.{u,u + 1} f (𝟙 (Δ[0] : SSet.{u}))
    rw [← Category.assoc, show L.map (LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
      (f ×ₘ 𝟙 (Δ[0] : SSet.{u}))) ≫ (uliftJoinIso K Δ[0]).hom = _ from hj, Category.assoc,
      Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    apply congrArg ((uliftJoinIso.{u,u + 1} J Δ[0]).hom ≫ ·)
    apply congrArg LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
    change (L.map f ≫ 𝟙 _ ×ₘ L.map (𝟙 (Δ[0] : SSet.{u})) ≫ (uliftStdIso ⦋0⦌).hom) =
      (𝟙 _ ≫ L.map f ×ₘ (uliftStdIso ⦋0⦌).hom ≫ 𝟙 _)
    rw [Category.comp_id, Category.id_comp, Category.comp_id,
      show L.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from L.map_id _, Category.id_comp]
  let e := uliftJoinStdIso.{u,u + 1} J ⦋0⦌
  let e' := uliftJoinStdIso.{u,u + 1} K ⦋0⦌
  have hinv : e.inv ≫ L.map (simplicialRightConeFunctor.map f) =
      simplicialRightConeFunctor.map (L.map f) ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    rw [Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simp only [compactTestCone, Functor.map_comp, Category.assoc]
  exact congrArg (· ≫ L.map c ≫ printedCovariantYonedaRestriction x) hinv

/-- The corepresented functor detects colimits along a cofinal reindexing of the cone. -/
private theorem isColimitDiagram_compactTestCone_reindex_iff {J K C : SSet.{u}}
    {f : J ⟶ K} (hf : IsCofinal f) (x : C _⦋0⦌) (c : simplicialRightCone K ⟶ C) :
    IsColimitDiagram (compactTestCone x (simplicialRightConeFunctor.map f ≫ c)) ↔
      IsColimitDiagram (compactTestCone x c) := by
  rw [compactTestCone_reindex]
  exact ((isCofinal_cofinalLift_iff.{u, u + 1} f).2 hf).isColimitDiagram_reindex_iff _

/-- An isomorphism of simplicial sets is fully faithful. -/
private theorem isFullyFaithful_of_isIso {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    SimplicialMap.IsFullyFaithful f :=
  ((SimplicialMap.isGeometricEquivalence_iff f).1
    (SimplicialMap.IsCategoricalEquivalence.of_isIso f)).1

/-- A κ-directed poset is filtered. -/
private theorem isFiltered_of_kappaDirected {P : Type u} [PartialOrder P] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (h : ∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) :
    CategoryTheory.IsFiltered P := by
  have hfin : ∀ S : Set P, S.Finite → ∃ b : P, ∀ a ∈ S, a ≤ b := fun S hS ↦
    h S (by
      have : Finite S := hS.to_subtype
      exact hasCardinalLT_of_finite _ _ hκ.aleph0_le)
  obtain ⟨b, -⟩ := hfin ∅ Set.finite_empty
  have : Nonempty P := ⟨b⟩
  have : IsDirected P (· ≤ ·) := ⟨fun a a' ↦ by
    obtain ⟨b, hb⟩ := hfin {a, a'} (Set.toFinite _)
    exact ⟨b, hb a (by simp), hb a' (by simp)⟩⟩
  infer_instance

variable [MM : ModelCategory MarkedSSet.{u}]
  (hC : HomotopicalAlgebra.cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
  (hF : ∀ X : MarkedSSet.{u}, IsFibrant X ↔ X.obj.Quasicategory ∧
    ∀ e : (Δ[1] : SSet.{u}) ⟶ X.obj,
      e ∈ X.marked ↔ Nonempty (Edge.mk' (yonedaEquiv e)).InvStruct)

set_option backward.isDefEq.respectTransparency false in
/-- **The strict compactness test.** Fix the absolute marked model of `Cat∞`, and let `C` be a
small quasicategory, regarded as the bifibrant object `C♮` of the model. Then `C` passes the test
at `κ` when the following holds for every κ-directed poset `P`, every pointwise bifibrant
diagram `G : P ⥤ Set⁺` and every ordinary colimit cocone `c` on `G` with bifibrant apex: the
functor corepresented by `C♮` in the coherent nerve of the bifibrant objects carries the coherent
nerve of `c` to a colimit diagram of spaces.

This is the condition reached in the printed proof of (3) ⇒ (5) of HTT Proposition 5.4.1.2,
after reduction to κ-directed posets and rectification. -/
@[expose] public def StrictFilteredCompactTest (κ : Cardinal.{u}) (C : SmallQuasicategory.{u}) :
    Prop :=
  letI : ModelCategory SharpEnrichment.{u} := inferInstanceAs (ModelCategory MarkedSSet.{u})
  letI : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let y : (modelBifibrantNerve.{u, u + 1, u} SharpEnrichment.{u}) _⦋0⦌ :=
    (coherentNerveVertexEquiv _).symm (ULift.up (bifibrantObjectEquiv hF hC C))
  ∀ (P : Type u) [PartialOrder P], (∀ S : Set P, HasCardinalLT S κ → ∃ b : P, ∀ a ∈ S, a ≤ b) →
    ∀ (G : P ⥤ SharpEnrichment.{u}) (h : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j))
      (c : Cocone G) (hc : IsCofibrant c.pt ∧ IsFibrant c.pt), IsColimit c →
      IsColimitDiagram (compactTestCone y (bifibrantCoconeNerve (pointwiseBifibrantCocone h c hc)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
include hW in
/-- **Reduction of κ-compactness in `Cat∞` to strict cones.** For a regular cardinal `κ`, an
object of `Cat∞` that passes the strict compactness test at `κ` is κ-compact.

The proof follows the printed argument for (3) ⇒ (5) of HTT Proposition 5.4.1.2 up to the
point where the corepresented functor is evaluated on a strict diagram. A small κ-filtered
colimit diagram is first restricted to a cofinal κ-directed poset. The restricted diagram is
then replaced by the nerve of a projectively bifibrant strict diagram. Its strict colimit cone is
a colimit diagram by Theorem 4.2.4.1. Two colimit diagrams on homotopic diagrams are homotopic,
and the corepresented functor only sees cones up to homotopy. -/
public theorem isKappaCompactObject_of_strictFilteredCompactTest {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (x : catInfinity.{u} _⦋0⦌)
    (hx : StrictFilteredCompactTest hC hF κ (catInfinity.vertexEquiv x)) :
    IsKappaCompactObject.{u + 1, u, u} κ x := by
  refine ⟨⟨inferInstance, hκ, fun _ p ↦ exists_small_colimitDiagram_catInfinity p⟩, ?_⟩
  intro K _ hK c hc
  obtain ⟨P, _, v, hdir, hv, hcv⟩ :=
    CompactEssentiallySmall.exists_kappaDirectedPoset_colimitRestriction hK c hc
  rw [← isColimitDiagram_compactTestCone_reindex_iff hv]
  let c₁ := simplicialRightConeFunctor.map v ≫ c
  change IsColimitDiagram (compactTestCone x c₁)
  change IsColimitDiagram c₁ at hcv
  have : CategoryTheory.IsFiltered P := isFiltered_of_kappaDirected hκ hdir
  -- The absolute marked model and its coherent nerve.
  let : ModelCategory SharpEnrichment.{u} := MM
  obtain ⟨-, -, hLP, -⟩ := exists_absoluteModelNerveIso.{u}
  let : IsLocallyPresentable.{u} SharpEnrichment.{u} := hLP
  let : EnrichedOrdinaryCategory SSet.{u} SharpEnrichment.{u} := sharpEnrichedOrdinaryCategory
  let : HasLimitsOfSize.{u, u} SharpEnrichment.{u} := hasLimitsOfSize_of_isLocallyPresentable
  obtain ⟨I₀, J₀, hI₀s, hJ₀s, hI₀, hJ₀⟩ :=
    OriginalModelSmallColimits.exists_absoluteModel_generators hC hW
  let : IsSmall.{u} I₀ := hI₀s
  let : IsSmall.{u} J₀ := hJ₀s
  have hA := absoluteMarked_isSimplicialModelCategory hC hW
  let : (simplicialNerveFunctor.obj simplicialModel.{u}).Quasicategory :=
    absoluteModelNerve_quasicategory hC hW
  let e := nerveIso hC hF
  rw [← isColimitDiagram_compactTestCone_comp_iff (isFullyFaithful_of_isIso e.hom) x c₁]
  have hc₂ : IsColimitDiagram (c₁ ≫ e.hom) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) c₁).2 hcv
  -- Rectify the base diagram.
  let PM := projectiveDiagramModelCategory P SharpEnrichment.{u} I₀ J₀ hI₀ hJ₀
  let := PM
  obtain ⟨hFib, hWd, hCof⟩ := projectiveDiagramModelCategory_classes (J := P)
    (A := SharpEnrichment.{u}) I₀ J₀ hI₀ hJ₀
  have hC' : HomotopicalAlgebra.cofibrations (P ⥤ SharpEnrichment.{u}) ≤
      injectiveCofibrations P SharpEnrichment.{u} :=
    hCof ▸ LocalModelStructure.projectiveCofibrations_le_injectiveCofibrations'
  let M := OriginalOrdinaryStrictModelComparison.projectiveOfSimplicialModel
    (A := SharpEnrichment.{u}) (I := P) I₀ J₀ hI₀ hJ₀ hA hC' hFib hWd
  obtain ⟨y, hy⟩ := exists_diagram_representative M.isCategoricalEquivalence
    (simplicialRightConeDiagram.app _ ≫ c₁ ≫ e.hom)
  rw [M.comparison_vertex y] at hy
  let G := (M.representative y).obj
  let : IsCofibrant G := (M.representative y).property.1
  let : IsFibrant G := (M.representative y).property.2
  have hG : ∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j) :=
    diagram_pointwise_bifibrant hC' hFib.le G
  -- The strict colimit cone has a bifibrant apex.
  let cG := colimit.cocone G
  have hcG : IsColimit cG := colimit.isColimit G
  have hcpt : IsCofibrant cG.pt ∧ IsFibrant cG.pt := by
    refine ⟨allCofibrant hC _, (hF _).2 ?_⟩
    exact quasicategory_and_marked_iff_of_filtered_isColimit (D := G) hcG
      (fun j ↦ ((hF _).1 (hG j).2).1) (fun j ↦ ((hF _).1 (hG j).2).2)
  have hw : WeakEquivalence (colimit.desc G cG) := by
    rw [colimit.desc_cocone]
    infer_instance
  have hq := OriginalModelSmallColimits.projectiveColimitNerveTest hA I₀ J₀ hI₀ hJ₀ P G
    (OriginalModelSmallColimits.projectiveCofibrations_of_isCofibrant hFib hWd G) hG cG hcpt hw
  -- Compare the strict cone with the given one.
  have hbase : AreHomotopic
      (simplicialRightConeDiagram.app _ ≫
        bifibrantCoconeNerve (pointwiseBifibrantCocone hG cG hcpt))
      (simplicialRightConeDiagram.app _ ≫ c₁ ≫ e.hom) := by
    rw [bifibrantCoconeNerve_base, areHomotopic_iff_functionSpaceIsoClass_eq]
    exact hy
  have hhom := areHomotopic_of_isColimitDiagram_of_areHomotopic_base hq hc₂ hbase
  have hvx : e.hom.app (op ⦋0⦌) x = (coherentNerveVertexEquiv _).symm
      (ULift.up (bifibrantObjectEquiv hF hC (catInfinity.vertexEquiv x))) := by
    apply (coherentNerveVertexEquiv simplicialModel.{u}).injective
    rw [Equiv.apply_symm_apply]
    exact coherentNerveVertexEquiv_naturality (comparison hC hF) x
  rw [hvx]
  exact (isColimitDiagram_compactTestCone_iff_of_areHomotopic _ hhom).1
    (hx P hdir G hG cG hcpt hcG)

end

end CompactStrictRectification

end HigherToposTheory
