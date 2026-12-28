module

import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedKanLabelFamily
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedEndpointComparison
import all HigherToposTheory.Chapter7.HypercoverCompletedHomComparison
import all HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter5.CovariantDiagramLabels

/-! Strict coefficient restrictions of the actual completed Kan labels. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HoyoisLocalizedComparison HypercoverIndex HypercoverExInfinity
  EnrichedFunctorCategory NativeCoherentOpposite LocalModelStructure

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] diagramSimplicialEnrichment

variable (C : Type u) [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev raisedKanNerve :=
  simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u, u + 1} KanCat.{u})

/-- Use the same ordinary source projection and the same reversed coefficient
label as the completed Hom comparison, retaining the Kan label before value lift. -/
private def completedKanLabelOn {T : SSet.{u + 1}}
    (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    UL.obj T ⟶ UL.obj raisedKanNerve.{u} :=
  UL.map (lift (q ≫ dualCoefficientLabel C ≫ (reversedNerveIso (R C)).hom)
      (r ≫ boundedRaisedHomProjection C J X) ≫
    nerveProductPair (NativeCoherentOpposite.O (R C)) (R C) ≫
    simplicialNerveFunctor.map (completedPairKanLabels C))

/-- Restriction commutes strictly with Kan labelling, in particular on every
face and degeneracy in the coefficient diagram. -/
private theorem completedKanLabelOn_pre {T T' : SSet.{u + 1}}
    (i : T' ⟶ T) (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    UL.map i ≫ completedKanLabelOn C J X r q = completedKanLabelOn C J X (i ≫ r) (i ≫ q) := by
  unfold completedKanLabelOn
  rw [← UL.map_comp, ← Category.assoc, CartesianMonoidalCategory.comp_lift]
  simp only [Category.assoc]

set_option maxHeartbeats 650000 in
/-- The raw evaluation of the whole label recovers the exact original
completed chart value. -/
private theorem completedKanLabelOn_raw {T : SSet.{u + 1}}
    (r : T ⟶ BoundedMappingIndex J X)
    (q : T ⟶ simplicialNerveFunctor.obj (raisedCompletedPresheaves C)) :
    completedKanLabelOn C J X r q ≫ completedRawValue.{u} =
      UL.map (boundedCompletedHomPair C J X r q) ≫ oppositeStrictPairing C := by
  have hl : UL.map (simplicialNerveFunctor.map (completedPairKanLabels C)) ≫ completedRawValue.{u} =
      liftedSimplicialNerveMap (completedStrictHomFunctor C) := by
    rw [completedRawValue, StrictDiagram.liftedSimplicialNerveMap_precomp, completedPairKanLabels_raw]
  unfold completedKanLabelOn
  simp only [UL.map_comp, Category.assoc, hl]
  rw [oppositeStrictPairing, strictNervePairing, map_nerveHomDiagram]
  unfold nerveHomDiagram
  simp only [boundedCompletedHomPair, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd, Category.assoc, UL.map_comp]

end

end HigherToposTheory.HoyoisTestSpaceNaturality
