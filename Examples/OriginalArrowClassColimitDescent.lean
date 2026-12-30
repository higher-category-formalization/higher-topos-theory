module

import HigherToposTheory.Chapter6.OriginalArrowClassColimitDescent
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter4.WeaklyContractibleColimits
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import LeanFormalizations.Quasicategories.CartesianInverseEdges
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import all Examples.ArrowClassColimitDescent

/-! The actual restriction arrows on the cone traversing the walking isomorphism. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ArrowClassColimitDescent
open scoped Simplicial

namespace HigherToposTheory.Examples.ArrowClassColimitDescent

noncomputable section

local instance : walk.KanComplex := walkKanComplex

private theorem pullbackStable : IsPullbackStableArrowClass equivalenceArrows :=
  fun _ _ _ ↦ mem_equivalenceArrows _

private theorem hasPullbacks : ∀ p : (Λ[2, 2] : SSet.{0}) ⟶ walk, ∃ c, IsInfinityLimit p c :=
  isCartesianFibration_arrowTarget_iff_cospanLimits.1 walkArrowTarget

private abbrev classCartesian : IsCartesianFibration (arrowClassTarget equivalenceArrows) :=
  isCartesianFibration_arrowClassTarget pullbackStable hasPullbacks

private theorem walkUniversal : HasUniversalColimitsOfShape K walk := by
  apply (hasUniversalColimitsOfShape_iff_cartesianTransformation walkArrowTarget walkColimits).2
  intro α _ _
  let c := α ≫ arrowEndpoint walk 0
  have hK : HigherToposTheory.IsWeaklyContractible K :=
    isWeaklyContractible_nerve_of_isTerminal (Fin.isTerminalLast 1)
  have hEdge (e : walk _⦋1⦌) : IsIso (HomotopyCategory.homMk (Edge.mk' e)) := by
    apply (isIso_homMk_iff_nonempty_invStruct _).2
    exact edge_mem_equivalenceCore_iff.mp
      (range_le_equivalenceCore_of_kanComplex (𝟙 walk) (op ⦋1⦌) ⟨e, rfl⟩)
  exact (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible hK
    (simplicialRightConeDiagram.app K ≫ c) (fun e ↦ hEdge _) c rfl).2 (fun e ↦ hEdge _)

private theorem movingDescends : Descends equivalenceArrows q := by
  let : InnerFibration (arrowEndpoint walk 1) := walkArrowTarget.innerFibration
  intro α _ _ _ _
  refine ⟨fun e ↦ ?_, mem_equivalenceArrows _⟩
  apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
  apply (isCartesianEdge_iff_shared _ _).2
  apply LeanFormalizations.Quasicategories.isCartesianEdge_of_invStruct
  exact edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 ((ihom (Δ[1] : SSet.{0})).obj walk))
      (op ⦋1⦌) ⟨SSet.yonedaEquiv (e ≫ α), rfl⟩)

private theorem movingVertices :
    (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) ≠
      (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) := by
  have hq : simplicialRightConeDiagram.app K ≫ q = nerveMap diagram := nerveCoconeDiagram_inl _
  rw [hq]
  intro h
  have he := congrArg (WalkingIso.equivBool.{0} ∘ nerveEquiv) h
  change WalkingIso.equivBool.{0} (diagram.obj 0) = WalkingIso.equivBool.{0} (diagram.obj 1) at he
  simp [diagram] at he

/-- The native restriction and the restriction to the actual marked pullback
on the lifted base both give equivalences for this moving cone. -/
example :
    (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) ≠
      (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (1 : Fin 2)) ∧
    categoricalEquivalences (MarkedSSet.flatMapOverPrecomp
      (markedDiagramRestriction (simplicialRightConeDiagram.app K) q)
      (markedArrowClass equivalenceArrows classCartesian)) ∧
    categoricalEquivalences (MarkedSSet.markedSectionRestriction
      (simplicialRightConeDiagram.app ((SSet.uliftFunctor.{2, 0}).obj K))
      (liftedMarkedArrowClassOnCone.{0, 1} q classCartesian)).hom ∧
    HasSimplicialHomotopyInverse (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
      (arrowClassPullbackTarget equivalenceArrows) q) := by
  have h := (categoricalEquivalences_markedRestriction_iff_descends
    q q_colimit pullbackStable hasPullbacks walkColimits walkUniversal).2 movingDescends
  refine ⟨movingVertices, h, ?_, ?_⟩
  · apply (MarkedSSet.categoricalEquivalences_markedSectionRestriction_iff _ _).2
    exact (categoricalEquivalences.arrow_mk_iso_iff
      (arrowClassSectionLiftComparison.{0, 1} q classCartesian)).1
        ((categoricalEquivalences_uliftFunctor_map_iff _).2 h)
  · exact (hasSimplicialHomotopyInverse_pullbackSectionRestriction_iff_descends
      q q_colimit pullbackStable hasPullbacks walkColimits walkUniversal).2 movingDescends

/-- Applying the original TFAE to the two classifiers of the actual arrow
projections produces both classifier colimit conclusions for the moving cone. -/
example
    (f : (SSet.uliftFunctor.{2, 0}).obj walk ⟶ catInfinity.{1}.op)
    (f' : (SSet.uliftFunctor.{2, 0}).obj walk ⟶ spaces.{1}.op)
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClass.{0, 1} classCartesian) f)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{2, 0}).map (arrowClassPullbackTarget equivalenceArrows)) f') :
    IsColimitDiagram (uliftRightConeDiagram.{0, 2} q ≫ f) ∧
      IsColimitDiagram (uliftRightConeDiagram.{0, 2} q ≫ f') := by
  have h := tfae_of_original_classifiers q q_colimit pullbackStable hasPullbacks
    walkColimits walkUniversal f f' hf hf'
  exact ⟨(h.out 1 3).2 movingDescends, (h.out 2 3).2 movingDescends⟩

end

end HigherToposTheory.Examples.ArrowClassColimitDescent
