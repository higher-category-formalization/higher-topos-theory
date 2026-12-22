module

import HigherToposTheory.Chapter4.MarkedProjectiveColimitRecognition
import HigherToposTheory.Chapter1.ProjectiveCofibrantSpans
import all HigherToposTheory.Chapter4.CatInfinityMarkedModel
import all HigherToposTheory.Chapter4.OriginalModelSmallColimits
import all HigherToposTheory.Chapter4.DiscreteIndexNativeReplacement

/-!
The naturally marked interval receives the two distinct endpoint inclusions.
For each inclusion take the span with the identity as second arrow. Its
pushout has the interval itself as apex and the chosen endpoint as right leg.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory MarkedSSet OriginalModelSmallColimits CatInfinityMarkedModel
open scoped Simplicial

namespace HigherToposTheory.Examples.MarkedProjectiveColimitRecognition

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev point : MarkedSSet.{0} := markedValue ⟨Δ[0], inferInstance⟩
private abbrev interval : MarkedSSet.{0} := markedValue ⟨Δ[1], inferInstance⟩

private def endpoint (i : Fin 2) : point ⟶ interval where
  hom := SSet.const (stdSimplex.obj₀Equiv.symm i)
  map_mem := by
    intro e _
    rw [SSet.comp_const]
    exact interval.const_mem _

private abbrev diagram (i : Fin 2) : WalkingSpan ⥤ SharpEnrichment.{0} :=
  span (endpoint i) (𝟙 point)

private def cocone (i : Fin 2) : Cocone (diagram i) :=
  PushoutCocone.mk (𝟙 interval) (endpoint i) (by rw [Category.comp_id, Category.id_comp])

private def colim (i : Fin 2) : IsColimit (cocone i) :=
  PushoutCocone.IsColimit.mk _ (fun s ↦ s.inl) (fun _ ↦ Category.id_comp _)
    (fun s ↦ s.condition.trans (Category.id_comp _))
    (fun _ _ h _ ↦ (Category.id_comp _).symm.trans h)

theorem moving_leg : (cocone 0).ι.app WalkingSpan.right ≠ (cocone 1).ι.app WalkingSpan.right := by
  change endpoint 0 ≠ endpoint 1
  intro h
  have e := congrArg (fun f : point ⟶ interval ↦ SSet.yonedaEquiv (n := ⦋0⦌) f.hom) h
  simp only [endpoint, SSet.yonedaEquiv_const] at e
  exact absurd (stdSimplex.obj₀Equiv.symm.injective e) (by decide)

section Model

local instance markedModel : ModelCategory MarkedSSet.{0} :=
  exists_absoluteMarkedModelCategory.{0}.choose

local instance model : ModelCategory SharpEnrichment.{0} := markedModel
local instance enrichment : EnrichedOrdinaryCategory SSet.{0} SharpEnrichment.{0} :=
  sharpEnrichedOrdinaryCategory

private theorem cof : HomotopicalAlgebra.cofibrations MarkedSSet.{0} = MarkedSSet.cofibrations :=
  exists_absoluteMarkedModelCategory.{0}.choose_spec.1

private theorem weak : weakEquivalences MarkedSSet.{0} = absoluteCartesianEquivalences :=
  exists_absoluteMarkedModelCategory.{0}.choose_spec.2.1

private theorem projective (i : Fin 2) :
    projectiveCofibrations WalkingSpan SharpEnrichment.{0}
      ((Functor.isInitialConst WalkingSpan initialIsInitial).to (diagram i)) := by
  let P := projectiveCofibrations WalkingSpan MarkedSSet.{0}
  have : P.RespectsIso := by unfold P projectiveCofibrations; infer_instance
  let e : Arrow.mk (initial.to (diagram i)) ≅
      Arrow.mk ((Functor.isInitialConst WalkingSpan initialIsInitial).to (diagram i)) :=
    Arrow.isoMk (IsInitial.uniqueUpToIso initialIsInitial (Functor.isInitialConst _ initialIsInitial))
      (Iso.refl _)
  apply (P.arrow_mk_iso_iff e).mp
  refine (projectiveCofibrations_initial_to_span_iff (endpoint i) (𝟙 point)).2
    ⟨allCofibrant cof _, ?_, inferInstance⟩
  rw [cofibration_iff, cof, MarkedSSet.cofibrations_iff]
  exact ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩

private theorem comparison (i : Fin 2) : WeakEquivalence (colimit.desc (diagram i) (cocone i)) := by
  let e := (colimit.isColimit (diagram i)).coconePointUniqueUpToIso (colim i)
  exact inferInstanceAs (WeakEquivalence e.hom)

private theorem bifibrant (i : Fin 2) (j : WalkingSpan) :
    IsCofibrant ((diagram i).obj j) ∧ IsFibrant ((diagram i).obj j) := by
  have hF := exists_absoluteMarkedModelCategory.{0}.choose_spec.2.2.2.1
  refine ⟨allCofibrant cof _, ?_⟩
  rcases j with (_ | _ | _)
  · exact isFibrant_markedValue hF ⟨Δ[0], inferInstance⟩
  · exact isFibrant_markedValue hF ⟨Δ[1], inferInstance⟩
  · exact isFibrant_markedValue hF ⟨Δ[0], inferInstance⟩

private abbrev lifted (i : Fin 2) :=
  pointwiseBifibrantCocone (bifibrant i) (cocone i) (bifibrant i WalkingSpan.left)

/-- Recognition for the actual cocone, with both choices of endpoint. -/
theorem recognized (i : Fin 2) : IsColimitDiagram (bifibrantCoconeNerve (lifted i)) :=
  projectiveColimitNerveTest_sharp cof weak WalkingSpan (diagram i) (projective i)
    (bifibrant i) (cocone i) (bifibrant i WalkingSpan.left) (comparison i)

open DiscreteIndex
open scoped SSet.modelCategoryQuillen
attribute [local instance] kanQuillenModelCategory

/-- Test the specific replacement constructed from the raised ordinary
presheaf. Its comparison is a weak equivalence, without using `recognized`
or the converse direction of the nerve criterion. -/
theorem native (i : Fin 2) (Z : ForgetEnrichment SSet.{1}
    (bifibrantSimplicialCategory.{0,1,0,0} SharpEnrichment.{0})) :
    letI := hasTerminal_nativePresheaves (raisedIndex.{0,1} WalkingSpan)
    let c := (bifibrantCocone (lifted i)).homStrictCone Z
    ∃ R : InjectiveFibrantReplacement (ordinaryPresheaf.{0,1} (StrictEnrichedCocone.homConeTarget
        (F := bifibrantDiagram (pointwiseBifibrantDiagram (diagram i) (bifibrant i))) Z)),
      simplicialGeometricWeakEquivalences (c.map (nativeReplacement R).hom).lift := by
  let : IsLocallyPresentable.{0} SharpEnrichment.{0} := MarkedSSet.isLocallyPresentable
  obtain ⟨I, J, hI, hJ, hI₀, hJ₀⟩ := exists_absoluteModel_generators cof weak
  let := projectiveDiagramModelCategory WalkingSpan SharpEnrichment.{0} I J hI₀ hJ₀
  obtain ⟨hF, hW, hC⟩ := projectiveDiagramModelCategory_classes
    (A := SharpEnrichment.{0}) I J hI₀ hJ₀ (J := WalkingSpan)
  have : IsCofibrant (diagram i) := (isCofibrant_iff_of_isInitial _
    (Functor.isInitialConst WalkingSpan initialIsInitial)).2 ((cofibration_iff _).2 (hC ▸ projective i))
  have := comparison i
  obtain ⟨R, hR⟩ := isHomotopyLimit_ordinaryHomCone_of_projectiveColimit
    (bifibrant i) (cocone i) (bifibrant i WalkingSpan.left)
    (absoluteMarked_isSimplicialModelCategory cof weak) hF hW Z
  refine ⟨R, ?_⟩
  simp only [nativeReplacement, nativeComparison_eq]
  exact (weakEquivalence_iff _).1 (inferInstance : WeakEquivalence
    (R.comparison (ordinaryCone.{0,1} ((bifibrantCocone (lifted i)).homStrictCone Z)) ≫
      (nativeLimitIso.{0,1} R.diagram).hom))

end Model

end

end HigherToposTheory.Examples.MarkedProjectiveColimitRecognition
