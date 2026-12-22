module

import HigherToposTheory.Chapter4.OriginalModelSmallLimitsAndColimits
import HigherToposTheory.Chapter1.WeakSaturationMinimality
import all HigherToposTheory.Chapter3.MarkedPresentability
import all Examples.MarkedProjectiveColimitRecognition
import all Examples.OriginalModelSmallLimits

/-!
# Both variances of HTT Corollary 4.2.4.8

Use the same marked span in both variances, moving the inclusion of the
point between the two endpoints of the interval. Then test both extensions
on distinct simplicial maps into `Cat∞` itself.
-/

open CategoryTheory HomotopicalAlgebra Limits SSet
open HigherToposTheory.OriginalModelSmallColimits
open scoped Simplicial

namespace HigherToposTheory.Examples.OriginalModelSmallLimitsAndColimits

noncomputable section

section Marked

open MarkedSSet CatInfinityMarkedModel
open MarkedProjectiveColimitRecognition (markedModel model diagram bifibrant cof weak moving_leg)

attribute [local instance] markedModel model HigherToposTheory.OriginalModelSmallColimits.sharp

private abbrev spanNerve (i : Fin 2) :=
  bifibrantDiagramNerve (pointwiseBifibrantDiagram (diagram i) (bifibrant i))

/-- The ordinary-index constructors extend the very same diagram, with
no recognition hypothesis left for the marked model. -/
theorem movingOrdinary (i : Fin 2) :
    (∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpan)) ⟶
        modelBifibrantNerve SharpEnrichment.{0},
      simplicialLeftConeDiagram.app _ ≫ q = spanNerve i ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpan)) ⟶
        modelBifibrantNerve SharpEnrichment.{0},
      simplicialRightConeDiagram.app _ ≫ q = spanNerve i ∧ IsColimitDiagram q) := by
  obtain ⟨I, J, hI, hJ, hi, hj⟩ := exists_absoluteModel_generators cof weak
  exact ⟨exists_ordinary_limitDiagram_absoluteModel cof weak
      (injectiveLimitNerveTest_sharp cof weak) WalkingSpan (spanNerve i),
    @exists_ordinary_colimitDiagram SharpEnrichment.{0} _ model _ MarkedSSet.isLocallyPresentable
      (absoluteMarked_isSimplicialModelCategory cof weak) I J hI hJ hi hj
      WalkingSpan _ (spanNerve i)⟩

/-- Apply the combined theorem, using weak saturation for both generating
families of the actual model. The first arrow of the span moves. -/
theorem movingSmall : (diagram 0).map WalkingSpan.Hom.fst ≠ (diagram 1).map WalkingSpan.Hom.fst ∧
    ∀ i, (∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpan)) ⟶
        modelBifibrantNerve SharpEnrichment.{0},
      simplicialLeftConeDiagram.app _ ≫ q = spanNerve i ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpan)) ⟶
        modelBifibrantNerve SharpEnrichment.{0},
      simplicialRightConeDiagram.app _ ≫ q = spanNerve i ∧ IsColimitDiagram q) := by
  refine ⟨moving_leg, fun i ↦ ?_⟩
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve WalkingSpan)) :=
    fun d ↦ small_of_injective (ULift.down_injective : Function.Injective
      (ULift.down : ULift.{1} ((nerve WalkingSpan).obj d) → (nerve WalkingSpan).obj d))
  let : IsLocallyPresentable.{0} SharpEnrichment.{0} := MarkedSSet.isLocallyPresentable
  refine exists_small_limit_and_colimitDiagrams (absoluteMarked_isSimplicialModelCategory cof weak)
    ?_ (spanNerve i)
  let : IsLocallyPresentable.{0} MarkedSSet.{0} := MarkedSSet.isLocallyPresentable
  obtain ⟨I, J, hI, hJ, hi, hj⟩ := exists_absoluteModel_generators cof weak
  refine ⟨I, J, hI, hJ, ?_, ?_⟩
  · change HomotopicalAlgebra.cofibrations MarkedSSet.{0} = weakSaturation.{0} I
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable I, hi, trivialFibrations_llp]
  · change trivialCofibrations MarkedSSet.{0} = weakSaturation.{0} J
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable J, hj, fibrations_llp]

end Marked

open OriginalModelSmallLimits (selection)

/-- Both extensions in `Cat∞` on the two distinct point selections. -/
theorem movingCatInfinity : selection false ≠ selection true ∧ ∀ b,
    (∃ q : simplicialLeftCone Δ[1] ⟶ catInfinity.{0},
      simplicialLeftConeDiagram.app _ ≫ q = selection b ∧ IsLimitDiagram q) ∧
    (∃ q : simplicialRightCone Δ[1] ⟶ catInfinity.{0},
      simplicialRightConeDiagram.app _ ≫ q = selection b ∧ IsColimitDiagram q) := by
  obtain ⟨hne, hlim⟩ := OriginalModelSmallLimits.movingCatInfinity
  refine ⟨hne, fun b ↦ ⟨hlim b, ?_⟩⟩
  let : FunctorToTypes.Small.{0} (Δ[1] : SSet.{1}) := by
    intro d
    let : Finite ((Δ[1] : SSet.{1}).obj d) := Finite.of_injective _ stdSimplex.objEquiv.injective
    infer_instance
  exact exists_small_colimitDiagram_catInfinity (selection b)

end

end HigherToposTheory.Examples.OriginalModelSmallLimitsAndColimits
