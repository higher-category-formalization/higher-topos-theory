module

public import HigherToposTheory.Chapter2.CovariantQuillenBaseChange

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CategoricalGluing

/-!
# Covariant Quillen equivalence under base change

[HTT Remark 2.1.4.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=89),
April 9, 2017, printed p. 71. Cobase change along the monic base inclusions in
the relative left cones shows that pushforward reflects covariant equivalences.
The counit at a left fibration is a covariant equivalence by strict pullback
of the base equivalence. The adjoint-map criterion applies to the original
pushforward and pullback over arbitrary simplicial sets.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories (rightFibrations leftFibrations_iff_op_rightFibrations)

universe u

namespace HigherToposTheory

variable {S T X : SSet.{u}}

/-- Changing the base of an actual relative left cone along a categorical
equivalence is a categorical equivalence. -/
theorem isCategoricalEquivalence_simplicialRelativeLeftConePostcompose (f : X ⟶ S) {j : S ⟶ T}
    (hj : SimplicialMap.IsCategoricalEquivalence j) :
    SimplicialMap.IsCategoricalEquivalence (simplicialRelativeLeftConePostcompose f j) := by
  let : Mono (simplicialRelativeLeftConeBase f) := mono_simplicialRelativeLeftConeBase f
  exact .of_categoricalEquivalences _
    (categoricalEquivalences_of_isPushout_of_mono
      (isPushout_simplicialRelativeLeftConePostcompose f j).flip hj.categoricalEquivalences)

/-- Along a categorical equivalence of bases, postcomposition detects the
printed covariant equivalences. -/
theorem covariantHEquivalences_over_map_iff {j : S ⟶ T}
    (hj : SimplicialMap.IsCategoricalEquivalence j) {P Q : Over S} (f : P ⟶ Q) :
    covariantHEquivalences T ((Over.map j).map f) ↔ covariantHEquivalences S f := by
  refine ⟨fun hf ↦ ?_, covariantHEquivalences_over_map j f⟩
  rw [covariantHEquivalences_iff, ← simplicialRelativeLeftConeFunctor_map] at hf ⊢
  have h := (isCategoricalEquivalence_simplicialRelativeLeftConePostcompose P.hom hj).comp hf
  exact (isCategoricalEquivalence_simplicialRelativeLeftConePostcompose Q.hom hj).of_postcomp
    ((simplicialRelativeLeftConePostcompose_naturality j f).symm ▸ h)

/-- A left fibration over any simplicial set pulls a categorical equivalence
back to a categorical equivalence on the total spaces. -/
theorem isCategoricalEquivalence_pullback_fst_of_leftFibration {p : X ⟶ T} {j : S ⟶ T}
    (hp : IsLeftFibration p) (hj : SimplicialMap.IsCategoricalEquivalence j) :
    SimplicialMap.IsCategoricalEquivalence (pullback.fst p j) := by
  have hp' : rightFibrations (opFunctor.map p) :=
    (leftFibrations_iff_op_rightFibrations p).1 ((isLeftFibration_iff_leftFibrations p).1 hp)
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hp')).1
  have hj' : SimplicialMap.IsCategoricalEquivalence (opFunctor.map j) :=
    .of_categoricalEquivalences _ ((categoricalEquivalences_op_iff j).2 hj.categoricalEquivalences)
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply (categoricalEquivalences_op_iff (pullback.fst p j)).1
  rw [← PreservesPullback.iso_hom_fst opFunctor p j]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (hCart.isCategoricalEquivalence_pullback_fst hj').categoricalEquivalences

/-- At a left fibration the counit of the strict base-change adjunction is a
covariant equivalence. Its underlying map is the first pullback projection. -/
theorem covariantHEquivalences_covariantBaseChange_counit {j : S ⟶ T}
    (hj : SimplicialMap.IsCategoricalEquivalence j) (Y : Over T) (hY : IsLeftFibration Y.hom) :
    covariantHEquivalences T ((Over.mapPullbackAdj j).counit.app Y) :=
  covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence _
    (isCategoricalEquivalence_pullback_fst_of_leftFibration hY hj).categoricalEquivalences

/-- **HTT Remark 2.1.4.11.** The actual strict base-change adjunction satisfies
the adjoint-map criterion for a Quillen equivalence in the covariant models. -/
theorem covariantBaseChange_weakEquivalenceCriterion {j : S ⟶ T}
    (hj : SimplicialMap.IsCategoricalEquivalence j)
    [ModelCategory (Over S)] [ModelCategory (Over T)]
    (hW : weakEquivalences (Over S) = covariantHEquivalences S)
    (hW' : weakEquivalences (Over T) = covariantHEquivalences T)
    (hF' : fibrations (Over T) = covariantHFibrations T)
    (adj : IsQuillenAdjunction (Over.mapPullbackAdj j)) : adj.WeakEquivalenceCriterion := by
  intro P Y _ hY f
  have hFib : covariantHFibrations T (Over.mkIdTerminal.from Y) := by
    rw [← hF', ← fibration_iff]
    exact (isFibrant_iff_of_isTerminal _ Over.mkIdTerminal).1 hY
  have hCounit := covariantHEquivalences_covariantBaseChange_counit hj Y
    (isLeftFibration_hom_of_covariantHFibrations _ hFib)
  have hMap : weakEquivalences (Over S) f ↔ weakEquivalences (Over T) ((Over.map j).map f) := by
    rw [hW, hW']
    exact (covariantHEquivalences_over_map_iff hj f).symm
  rw [← hW'] at hCounit
  simp only [Adjunction.homEquiv_counit, weakEquivalence_iff]
  rw [hMap]
  exact ⟨fun hf ↦ (weakEquivalences (Over T)).comp_mem _ _ hf hCounit,
    (weakEquivalences (Over T)).of_postcomp _ _ hCounit⟩

/-- The covariant model structures give a Quillen equivalence for any
categorical equivalence of bases, witnessed by the original derived adjunction. -/
theorem exists_covariantQuillenEquivalence {j : S ⟶ T}
    (hj : SimplicialMap.IsCategoricalEquivalence j) :
    ∃ (M : ModelCategory (Over S)) (N : ModelCategory (Over T)), letI := M; letI := N
      cofibrations (Over S) = covariantCofibrations S ∧
      weakEquivalences (Over S) = covariantHEquivalences S ∧
      fibrations (Over S) = covariantHFibrations S ∧
      cofibrations (Over T) = covariantCofibrations T ∧
      weakEquivalences (Over T) = covariantHEquivalences T ∧
      fibrations (Over T) = covariantHFibrations T ∧
      ∃ adj : IsQuillenAdjunction (Over.mapPullbackAdj j), adj.leftDerived.IsEquivalence := by
  obtain ⟨M, N, hC, hW, hF, hC', hW', hF', adj⟩ := exists_covariantQuillenAdjunction j
  let := M
  let := N
  exact ⟨M, N, hC, hW, hF, hC', hW', hF', adj,
    adj.left_isEquivalence_iff_criterion.2 (covariantBaseChange_weakEquivalenceCriterion hj hW hW' hF' adj)⟩

end HigherToposTheory
