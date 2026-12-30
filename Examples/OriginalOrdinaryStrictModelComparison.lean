module

import all HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison
import all HigherToposTheory.Chapter4.BifibrantDiagramNerves
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import HigherToposTheory.Chapter1.ProjectiveCofibrantSpans
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter4.KanQuillenConeMappingTests

/-!
The span has a singleton at its apex and two points at the left endpoint.
Its left leg selects either point. Both projective comparison vertices retain the
ordinary spans, and the resulting coherent edges retain the distinct labels.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra
  Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.OriginalOrdinaryStrictModelComparison
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalOrdinaryStrictModelComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance : ModelCategory (WalkingSpan ⥤ SSet.{0}) :=
  projectiveKanQuillenModelCategory WalkingSpan
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _
local instance : IsLocallyPresentable.{0} SSet.{0} := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

private instance : IsSmall.{0} SSet.modelCategoryQuillen.I.{0} := isSmall_ofHoms _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private instance (b : Bool) : Mono (leg b) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  apply (mono_iff_injective _).2
  intro x y _
  change (show PUnit from x) = (show PUnit from y)
  exact Subsingleton.elim _ _

private abbrev movingSpan (b : Bool) := span (leg b) (𝟙 Point)

private theorem moving_bifibrant (b : Bool) :
    IsCofibrant (movingSpan b) ∧ IsFibrant (movingSpan b) := by
  refine ⟨(isProjectivelyCofibrant_span_iff (projectiveKanQuillenModelCategory_cofibrations WalkingSpan) _ _).2
    ⟨(modelCategoryQuillen.cofibration_iff (initial.to Point)).2 inferInstance,
      (modelCategoryQuillen.cofibration_iff (leg b)).2 inferInstance, inferInstance⟩, ?_⟩
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations]
  apply (projectiveFibrations_iff _).2
  intro i
  let ev := (CategoryTheory.evaluation WalkingSpan SSet.{0}).obj i
  have hY : IsFibrant (ev.obj (movingSpan b)) := by
    rcases i with (_ | _ | _)
    · exact (by infer_instance : IsFibrant Point)
    · exact (by infer_instance : IsFibrant Two)
    · exact (by infer_instance : IsFibrant Point)
  exact (isFibrant_iff_of_isTerminal (ev.map (terminal.from (movingSpan b)))
    (IsTerminal.isTerminalObj ev _ terminalIsTerminal)).1 hY

private abbrev hC : cofibrations (WalkingSpan ⥤ SSet.{0}) ≤ injectiveCofibrations WalkingSpan SSet :=
  projectiveKanQuillenModelCategory_cofibrations WalkingSpan ▸ projectiveCofibrations_le_injectiveCofibrations

private abbrev cmp := projective kanEnrichedTensors kanEnrichedCotensors
  kanEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
  kanBoundary_rlp SSet.modelCategoryQuillen.fibrations_eq.symm hC
  (projectiveKanQuillenModelCategory_fibrations WalkingSpan)
  (projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan)

private abbrev index := discreteSimplicialCategory (Cat.of WalkingSpan)
private abbrev nativeModel := projectiveModel index kanEnrichedTensors kanEnrichedCotensors
  kanEnrichedTensors_isModelCompatible SSet.modelCategoryQuillen.I SSet.modelCategoryQuillen.J
  kanBoundary_rlp SSet.modelCategoryQuillen.fibrations_eq.symm
private abbrev Native := EnrichedFunctorCategory SSet.{0} index SSet.{0}
private instance : ModelCategory Native := nativeModel.model

private def nativeSpan (b : Bool) : Native := EnrichedFunctorCategory.of (DiscreteIndex.enrich (movingSpan b))

private theorem nativeSpan_bifibrant (b : Bool) : IsCofibrant (nativeSpan b) ∧ IsFibrant (nativeSpan b) := by
  let e : Native ≌ (WalkingSpan ⥤ SSet.{0}) := DiscreteIndex.diagramEquivalence
  let R := e.functor
  let : R.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  have ho : R.obj (nativeSpan b) = movingSpan b := DiscreteIndex.forget_enrich _
  have h := moving_bifibrant b
  have hC' : cofibrations Native = EnrichedFunctorCategory.projectiveCofibrations := by
    rw [← trivialFibrations_llp]
    change (fibrations Native ⊓ weakEquivalences Native).llp = _
    rw [nativeModel.fibrations_eq, nativeModel.weakEquivalences_eq,
      EnrichedFunctorCategory.projectiveCofibrations]
  constructor
  · apply (isCofibrant_iff _).2
    apply (cofibration_iff _).2
    rw [hC', DiscreteIndex.projectiveCofibrations_iff_restrict,
      ← projectiveKanQuillenModelCategory_cofibrations]
    exact (cofibration_iff _).1 ((isCofibrant_iff_of_isInitial (R.map (initial.to (nativeSpan b)))
      (IsInitial.isInitialObj R _ initialIsInitial)).1 (ho.symm ▸ h.1))
  · apply (isFibrant_iff _).2
    apply (fibration_iff _).2
    rw [nativeModel.fibrations_eq]
    have hi := (isFibrant_iff_of_isTerminal (R.map (terminal.from (nativeSpan b)))
      (IsTerminal.isTerminalObj R _ terminalIsTerminal)).1 (ho.symm ▸ h.2)
    have hp := (fibration_iff _).1 hi
    rw [projectiveKanQuillenModelCategory_fibrations] at hp
    exact hp

private def sourceVertex (b : Bool) : cmp.source _⦋0⦌ := by
  change (enrichedNerve (bifibrantDiagrams index (⊤ : ObjectProperty SSet.{0})).FullSubcategory) _⦋0⦌
  exact (simplicialNerveVertexEquiv _).symm ⟨nativeSpan b, fun _ ↦ trivial, nativeSpan_bifibrant b⟩

theorem originalSpanAtVertex (b : Bool) : (cmp.representative (sourceVertex b)).obj = movingSpan b :=
  DiscreteIndex.forget_enrich _

private def label (b : Bool) :=
  (functionSpaceVertexEquiv _ _).symm (cmp.comparison.app (op ⦋0⦌) (sourceVertex b))

private def pointwiseSpan (b : Bool) := pointwiseBifibrantDiagram (movingSpan b) (fun j ↦ by
  let : IsCofibrant (movingSpan b) := (moving_bifibrant b).1
  let : IsFibrant (movingSpan b) := (moving_bifibrant b).2
  exact diagram_pointwise_bifibrant hC (projectiveKanQuillenModelCategory_fibrations WalkingSpan).le
    (movingSpan b) j)

private theorem label_eq (b : Bool) : label b = bifibrantDiagramNerve (pointwiseSpan b) := by
  rw [label, cmp.comparison_vertex]
  have e : cmp.representative (sourceVertex b) = ⟨movingSpan b, moving_bifibrant b⟩ :=
    ObjectProperty.FullSubcategory.ext (originalSpanAtVertex b)
  rw [e]
  rfl

private abbrev movingIndexEdge := ComposableArrows.mk₁ (WalkingSpan.Hom.fst)

set_option maxHeartbeats 1000000 in
theorem movingLabelsGiveDistinctOriginalEdges :
    (label false).app (op ⦋1⦌) (ULift.up movingIndexEdge) ≠
      (label true).app (op ⦋1⦌) (ULift.up movingIndexEdge) := by
  rw [label_eq, label_eq]
  intro h
  let l := liftedBifibrantOrdinary (SSet.{0})
  let c (b : Bool) := movingIndexEdge ⋙ (pointwiseSpan b ⋙ l)
  change ordinaryChainSimplex (c false) = ordinaryChainSimplex (c true) at h
  let x : SimplicialThickening (ULift.{1} (Fin 2)) := ⟨⟨0⟩⟩
  let y : SimplicialThickening (ULift.{1} (Fin 2)) := ⟨⟨1⟩⟩
  have readMap {S T : (modelBifibrantNerve.{0,1,0} (SSet.{0})) _⦋1⦌}
      (e : S = T) : HEq (S.map x y) (T.map x y) := e ▸ HEq.rfl
  have he : (ordinaryChainSimplex (c false)).map x y = (ordinaryChainSimplex (c true)).map x y :=
    eq_of_heq (readMap h)
  rw [ordinaryChainSimplex_map _ _ _ (by decide), ordinaryChainSimplex_map _ _ _ (by decide)] at he
  let p := SimplicialThickening.pathVertex (i := x) (j := y) (by decide)
  have h₀ := congrArg (fun a ↦ p ≫ a) he
  have hp : p ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
    CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  simp only [← Category.assoc, hp, Category.id_comp] at h₀
  have h₁ := (eHomEquiv _).injective h₀
  have h₂ : l.map ((pointwiseSpan false).map WalkingSpan.Hom.fst) =
      l.map ((pointwiseSpan true).map WalkingSpan.Hom.fst) := h₁
  let C := ULift.{0} (BifibrantObject SSet.{0})
  let : Category.{0} C := CategoryTheory.uliftCategory _
  let : EnrichedOrdinaryCategory SSet.{0} C :=
    { __ := uliftEnrichment (BifibrantObject SSet.{0})
      homEquiv := eHomEquiv SSet.{0} (C := BifibrantObject SSet.{0})
      homEquiv_id X := eHomEquiv_id SSet.{0} X.down
      homEquiv_comp {X Y Z} f g := eHomEquiv_comp SSet.{0}
        (show X.down ⟶ Y.down from f) (show Y.down ⟶ Z.down from g) }
  let e := SplitUniverseQuillen.ordinaryEquiv.{0,1} C
  let q := ULift.upFunctor (C := BifibrantObject SSet.{0}) ⋙ ForgetEnrichment.equivInverse SSet.{0} C
  change e.functor.map (q.map ((pointwiseSpan false).map WalkingSpan.Hom.fst)) =
    e.functor.map (q.map ((pointwiseSpan true).map WalkingSpan.Hom.fst)) at h₂
  have hh := congrArg (ForgetEnrichment.homTo SSet.{0}) (e.fullyFaithfulFunctor.map_injective h₂)
  change eHomEquiv SSet.{0} ((pointwiseSpan false).map WalkingSpan.Hom.fst) =
    eHomEquiv SSet.{0} ((pointwiseSpan true).map WalkingSpan.Hom.fst) at hh
  have h₃ : leg false = leg true := congrArg (fun f ↦ f.hom) ((eHomEquiv SSet.{0}).injective hh)
  exact Bool.noConfusion (congr($(h₃).app (op ⦋0⦌) (PUnit.unit : Point _⦋0⦌)))

/-- The fixed-target clause of HTT Remark 1.2.6.2 on the two distinct
coherent walking spans. The comparison vertex gives the nerve of the
actual strict span, equivalent to the supplied span in the same functor
quasicategory. -/
theorem movingSpanHasFixedTargetRepresentative (b : Bool) :
    ∃ x : cmp.source _⦋0⦌,
      let F := (cmp.representative x).obj
      letI : IsCofibrant F := (cmp.representative x).property.1
      letI : IsFibrant F := (cmp.representative x).property.2
      let G := pointwiseBifibrantDiagram F (diagram_pointwise_bifibrant hC
        (projectiveKanQuillenModelCategory_fibrations WalkingSpan).le F)
      (functionSpaceVertexEquiv _ _).symm (cmp.comparison.app (op ⦋0⦌) x) =
        bifibrantDiagramNerve G ∧ AreHomotopic (bifibrantDiagramNerve G) (label b) := by
  let : (modelBifibrantNerve.{0,1,0} (SSet.{0})).Quasicategory :=
    bifibrantNerve_quasicategory.{0,1,0,0} _ isSimplicialModelCategory_kanQuillen
  obtain ⟨x, hx⟩ := exists_diagram_representative cmp.isCategoricalEquivalence (label b)
  rw [cmp.comparison_vertex x] at hx
  exact ⟨x, cmp.comparison_vertex x, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hx⟩

set_option maxHeartbeats 900000 in
theorem movingSpanHasInjectiveRepresentative (b : Bool) :
    ∃ M : ModelCategory (WalkingSpan ⥤ SSet.{0}), letI := M
      ∃ (hc : cofibrations (WalkingSpan ⥤ SSet.{0}) = injectiveCofibrations WalkingSpan SSet)
        (hf : fibrations (WalkingSpan ⥤ SSet.{0}) ≤ projectiveFibrations WalkingSpan SSet)
        (N : StrictModelDiagramComparison hc.le hf) (x : N.source _⦋0⦌),
        functionSpaceIsoClass ((functionSpaceVertexEquiv _ _).symm (N.comparison.app _ x)) =
          functionSpaceIsoClass (label b) := by
  let : HasLimitsOfSize.{0,0} SSet.{0} := hasLimitsOfSize_of_isLocallyPresentable
  have hp : injectiveFibrations WalkingSpan SSet.{0} ≤ projectiveFibrations WalkingSpan SSet := by
    rw [← projectiveKanQuillenModelCategory_fibrations WalkingSpan, ← trivialCofibrations_rlp,
      injectiveFibrations, trivialCofibrations, projectiveKanQuillenModelCategory_cofibrations WalkingSpan,
      projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan]
    exact antitone_rlp (inf_le_inf_right _ projectiveCofibrations_le_injectiveCofibrations)
  obtain ⟨M, _, _, _, _, hc, _, hF, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory WalkingSpan SSet.{0} modelCategoryQuillen.I modelCategoryQuillen.J
      kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm
  let : ModelCategory (WalkingSpan ⥤ SSet.{0}) := M
  have hf : fibrations (WalkingSpan ⥤ SSet.{0}) ≤ projectiveFibrations WalkingSpan SSet := hF ▸ hp
  obtain ⟨N⟩ := nonempty_injective kanEnrichedTensors kanEnrichedCotensors
    kanEnrichedTensors_isModelCompatible modelCategoryQuillen.I modelCategoryQuillen.J
    kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hc hF hf
  let C := bifibrantSimplicialCategory.{0,1,0,0} SSet.{0}
  let hK (X Y : C) : (X ⟶[SSet.{1}] Y).KanComplex := by
    let H := EnrichedCategory.Hom (V := SSet.{0}) X.down.obj Y.down.obj
    let : H.KanComplex :=
      kanEnrichedTensors.kanComplex_hom kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
        X.down.obj Y.down.obj
    change ((SSet.uliftFunctor.{1,0}).obj H).KanComplex
    infer_instance
  let : (modelBifibrantNerve.{0,1,0} (SSet.{0})).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{1} C) _ _ hK
  obtain ⟨x, hx⟩ := exists_diagram_representative N.isCategoricalEquivalence (label b)
  exact ⟨M, hc, hf, N, x, hx⟩

end

end HigherToposTheory.Examples.OriginalOrdinaryStrictModelComparison
