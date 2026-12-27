module

public import HigherToposTheory.Chapter7.RelativeDiagramCoreRightFibrationRealization
public import HigherToposTheory.Chapter7.RelativeDiagramDiagonalRecognition
import HigherToposTheory.Chapter3.CartesianCategoricalEquivalenceBaseChange
import HigherToposTheory.Chapter2.CovariantSimplicialModel
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-! The relative-core diagonal of a right fibration over a Cartesian index
compares to the actual pullback along diagonal evaluation. -/

public section

open CategoryTheory Limits SSet
open HigherToposTheory.BisimplicialDiagonal LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

noncomputable section

variable {T E B : SSet.{u}} {g : T ⟶ E} {q : E ⟶ B}

/-- The comparison to the actual pullback, induced by naturality of diagonal evaluation. -/
def relativeDiagramCoreDiagonalRightFibrationPullbackMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    diagonal.obj (relativeDiagramCoreSimplicialDiagram (isCartesianFibration_composite_rightFibration hg hq)) ⟶
      pullback g (relativeDiagramCoreDiagonalEvaluation hq) :=
  pullback.lift (relativeDiagramCoreDiagonalEvaluation (isCartesianFibration_composite_rightFibration hg hq))
    (diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq _))
    (relativeDiagramCoreDiagonalEvaluation_rightFibrationMap hg hq _).symm

/-- The first projection of the comparison is evaluation into the original total space. -/
@[reassoc (attr := simp)]
theorem relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq ≫
      pullback.fst g (relativeDiagramCoreDiagonalEvaluation hq) =
        relativeDiagramCoreDiagonalEvaluation (isCartesianFibration_composite_rightFibration hg hq) :=
  pullback.lift_fst _ _ _

/-- The second projection of the comparison is the actual map to the original diagonal. -/
@[reassoc (attr := simp)]
theorem relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq ≫
      pullback.snd g (relativeDiagramCoreDiagonalEvaluation hq) =
        diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq
          (isCartesianFibration_composite_rightFibration hg hq)) :=
  pullback.lift_snd _ _ _

/-- The comparison is a categorical equivalence over an arbitrary simplicial base. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    categoricalEquivalences (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq) := by
  have hgCart : IsCartesianFibration g :=
    (isCartesianFibration_iff_shared g).2 (cartesianFibrations_of_rightFibrations g hg)
  have he := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation hq)
  have hf := (hgCart.isCategoricalEquivalence_pullback_fst he).categoricalEquivalences
  apply categoricalEquivalences.of_postcomp _ _ hf
  rw [relativeDiagramCoreDiagonalRightFibrationPullbackMap_fst]
  exact categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation _

/-- The same comparison as a map in the slice over the original relative-core diagonal. -/
def relativeDiagramCoreDiagonalRightFibrationPullbackOverMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    Over.mk (diagonal.map (relativeDiagramCoreSimplicialRightFibrationMap hg hq
        (isCartesianFibration_composite_rightFibration hg hq))) ⟶
      Over.mk (pullback.snd g (relativeDiagramCoreDiagonalEvaluation hq)) :=
  Over.homMk (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq)
    (relativeDiagramCoreDiagonalRightFibrationPullbackMap_snd hg hq)

/-- The comparison is a contravariant weak equivalence over the original diagonal. -/
theorem contravariantHEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackOverMap
    (hg : rightFibrations g) (hq : IsCartesianFibration q) :
    contravariantHEquivalences _ (relativeDiagramCoreDiagonalRightFibrationPullbackOverMap hg hq) := by
  rw [contravariantHEquivalences_iff]
  apply covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence
  change categoricalEquivalences (opFunctor.map (relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq))
  exact (categoricalEquivalences_op_iff _).2
    (categoricalEquivalences_relativeDiagramCoreDiagonalRightFibrationPullbackMap hg hq)

end
end HigherToposTheory
