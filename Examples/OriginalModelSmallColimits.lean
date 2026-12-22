module

import HigherToposTheory.Chapter4.OriginalModelSmallColimits
import HigherToposTheory.Chapter1.ProjectiveCofibrantSpans
import HigherToposTheory.Chapter1.DiagramModelStructures
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import HigherToposTheory.Chapter4.OriginalOrdinaryStrictModelComparison

/-!
Moving inputs for the ordinary-index form of HTT Corollary 4.2.4.8.

* The spans `Point ← Point → Two` whose left leg selects either point of `Two`
  are projectively cofibrant and objectwise Kan. They are inputs of the colimit
  test, which reads cofibrancy in the projective classes only.
* The fibrant replacement of each moving span in the injective model is
  injectively fibrant and objectwise weakly equivalent to the span. It is an
  input of the limit test.
* The actual absolute marked model of `Cat∞` meets the remaining hypotheses,
  so under the two tests for that model `Cat∞` has small colimits and limits.
-/

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open HigherToposTheory HigherToposTheory.OriginalModelSmallColimits
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalModelSmallColimits

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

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

/-- The moving span: its left leg selects the point `b` of `Two`. -/
abbrev movingSpan (b : Bool) : WalkingSpan ⥤ SSet.{0} := span (leg b) (𝟙 Point)

/-- The two moving spans differ: their left legs select different points. -/
theorem movingSpan_leg_ne : (movingSpan false).map WalkingSpan.Hom.fst ≠
    (movingSpan true).map WalkingSpan.Hom.fst := by
  intro h
  exact Bool.noConfusion (congr($(h).app (Opposite.op ⦋0⦌) (PUnit.unit : Point _⦋0⦌)))

section Projective

local instance : ModelCategory (WalkingSpan ⥤ SSet.{0}) :=
  projectiveKanQuillenModelCategory WalkingSpan

private theorem movingSpan_isCofibrant (b : Bool) : IsCofibrant (movingSpan b) :=
  (isProjectivelyCofibrant_span_iff (projectiveKanQuillenModelCategory_cofibrations WalkingSpan) _ _).2
    ⟨(modelCategoryQuillen.cofibration_iff (initial.to Point)).2 inferInstance,
      (modelCategoryQuillen.cofibration_iff (leg b)).2 inferInstance, inferInstance⟩

/-- Each moving span is projectively cofibrant in the sense used by the colimit
test `ProjectiveColimitNerveTest`. -/
theorem movingSpan_projectiveCofibrant (b : Bool) :
    projectiveCofibrations WalkingSpan SSet.{0}
      ((Functor.isInitialConst WalkingSpan initialIsInitial).to (movingSpan b)) :=
  let : IsCofibrant (movingSpan b) := movingSpan_isCofibrant b
  projectiveCofibrations_of_isCofibrant (projectiveKanQuillenModelCategory_fibrations WalkingSpan)
    (projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan) (movingSpan b)

/-- Each moving span is objectwise bifibrant. -/
theorem movingSpan_pointwise_bifibrant (b : Bool) (j : WalkingSpan) :
    IsCofibrant ((movingSpan b).obj j) ∧ IsFibrant ((movingSpan b).obj j) := by
  refine ⟨?_, ?_⟩
  · rw [isCofibrant_iff, modelCategoryQuillen.cofibration_iff]
    rcases j with (_ | _ | _) <;> exact inferInstanceAs (Mono (initial.to _))
  · rcases j with (_ | _ | _)
    · exact (by infer_instance : IsFibrant Point)
    · exact (by infer_instance : IsFibrant Two)
    · exact (by infer_instance : IsFibrant Point)

end Projective

/-- The fibrant replacement of each moving span in an injective model on spans
is injectively fibrant and objectwise weakly equivalent to the span. It is an
input of the limit test `InjectiveLimitNerveTest`. -/
theorem movingSpan_injectiveReplacement (b : Bool) :
    ∃ R : InjectiveFibrantReplacement (movingSpan b),
      ∀ j, IsFibrant (R.diagram.obj j) := by
  let : IsLocallyPresentable.{0} SSet.{0} := by
    let : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0
    exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : HasLimitsOfSize.{0,0} SSet.{0} := hasLimitsOfSize_of_isLocallyPresentable
  let : IsSmall.{0} SSet.modelCategoryQuillen.I.{0} := isSmall_ofHoms _
  let : IsSmall.{0} SSet.modelCategoryQuillen.J.{0} := by
    unfold SSet.modelCategoryQuillen.J
    infer_instance
  have hle : injectiveFibrations WalkingSpan SSet.{0} ≤ projectiveFibrations WalkingSpan SSet := by
    let : ModelCategory (WalkingSpan ⥤ SSet.{0}) := projectiveKanQuillenModelCategory WalkingSpan
    rw [← projectiveKanQuillenModelCategory_fibrations WalkingSpan,
      ← trivialCofibrations_rlp, injectiveFibrations,
      trivialCofibrations, projectiveKanQuillenModelCategory_cofibrations WalkingSpan,
      projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan]
    exact antitone_rlp (inf_le_inf_right _ projectiveCofibrations_le_injectiveCofibrations)
  obtain ⟨M, _, _, _, _, hc, hW, hF, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory WalkingSpan SSet.{0} modelCategoryQuillen.I
      modelCategoryQuillen.J kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm
  let : ModelCategory (WalkingSpan ⥤ SSet.{0}) := M
  let h := MorphismProperty.factorizationData (trivialCofibrations _) (fibrations _)
    (terminal.from (movingSpan b))
  let : IsFibrant h.Z := (isFibrant_iff _).2 (by
    rw [Subsingleton.elim (terminal.from h.Z) h.p]
    exact (fibration_iff _).2 h.hp)
  have hInj := isInjectivelyFibrant_of_isFibrant hF h.Z
  have hw : diagramWeakEquivalences WalkingSpan SSet.{0} h.i := hW ▸ h.hi.2
  refine ⟨⟨h.Z, h.i, hw, hInj⟩, fun j ↦ ?_⟩
  have hp : injectiveFibrations WalkingSpan SSet.{0}
      ((Functor.isTerminalConst WalkingSpan terminalIsTerminal).from h.Z) := hInj
  have hp' : projectiveFibrations WalkingSpan SSet.{0} _ := hle _ hp
  exact (isFibrant_iff_of_isTerminal (((Functor.isTerminalConst WalkingSpan terminalIsTerminal).from
    h.Z).app j) terminalIsTerminal).2 ((projectiveFibrations_iff _).1 hp' j)

section CatInfinity

open MarkedSSet CatInfinityMarkedModel

noncomputable local instance : EnrichedOrdinaryCategory SSet.{0} SharpEnrichment.{0} :=
  sharpEnrichedOrdinaryCategory

/-- The actual absolute marked model presents `Cat∞`, and under the two halves of
the Theorem 4.2.4.1 test for that model `Cat∞` has small colimits and limits. -/
example : ∃ M : ModelCategory MarkedSSet.{0},
    letI := M
    letI : ModelCategory SharpEnrichment.{0} := inferInstanceAs (ModelCategory MarkedSSet.{0})
    (ProjectiveColimitNerveTest SharpEnrichment.{0} →
      ∀ {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (p : K ⟶ catInfinity.{0}),
        ∃ q : simplicialRightCone K ⟶ catInfinity.{0},
          simplicialRightConeDiagram.app K ≫ q = p ∧ IsColimitDiagram q) ∧
    (InjectiveLimitNerveTest SharpEnrichment.{0} →
      ∀ {K : SSet.{1}} [FunctorToTypes.Small.{0} K] (p : K ⟶ catInfinity.{0}),
        ∃ q : simplicialLeftCone K ⟶ catInfinity.{0},
          simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q) := by
  obtain ⟨M, hC, hW, _, hF, _⟩ := exists_absoluteMarkedModelCategory.{0}
  exact ⟨M, fun hT _ _ p ↦
      exists_small_colimitDiagram_catInfinity_of_projectiveColimitNerveTest hC hW hF hT p,
    fun hT _ _ p ↦ exists_small_limitDiagram_catInfinity_of_injectiveLimitNerveTest hC hW hF hT p⟩

end CatInfinity

end

end HigherToposTheory.Examples.OriginalModelSmallColimits
