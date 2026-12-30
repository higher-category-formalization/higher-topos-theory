module

import HigherToposTheory.Chapter6.UniversalColimitsClassifier
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter6.SliceTopoi
import all Examples.SmallColimitDescentCoproducts

/-!
Condition (3) of HTT Theorem 6.1.3.9 for the ∞-category of spaces. The codomain fibration of
`spaces` is classified by the functor `spacesᵒᵖ ⟶ Cat_∞` with values `A ↦ spaces/A`, and this
functor preserves small limits. For two sets `A` and `B` it carries a coproduct cone of `A` and `B` to a
product cone, so `spaces/(A ⊔ B)` is the product of `spaces/A` and `spaces/B`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

noncomputable section

private theorem preservesSmallColimits_classifier
    {χ : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ ambientOppositeCatInfinity.{1}}
    (hχ : ClassifiesCartesianFibration (arrowEndpoint spaces.{0} 1) χ) :
    PresheafAmbient.PreservesSmallColimits.{0, 2} χ :=
  hχ.preservesSmallColimits_of_descent.{0, 1} spacesTopos.admitsSmallColimits
    fun _ _ _ h₁ hK ↦ spacesTopos.isColimitDiagram_iff_isCartesianTransformation h₁ hK

/-- The codomain fibration of spaces is classified by a functor that preserves small limits. -/
example : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ ambientOppositeCatInfinity.{1},
    ClassifiesCartesianFibration (arrowEndpoint spaces.{0} 1) χ ∧
      PresheafAmbient.PreservesSmallColimits.{0, 2} χ := by
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration_arrowTarget admitsFiniteColimits_op_spaces
  exact ⟨χ, hχ, preservesSmallColimits_classifier hχ⟩

/-- Every classifying functor of the codomain fibration of spaces carries a coproduct cone of two
sets to a colimit cone in the opposite of `Cat_∞`, that is, to a product cone in `Cat_∞`. -/
example (A : Bool → Type) : ∃ q : simplicialRightCone Two ⟶ spaces.{0},
    IsColimitDiagram q ∧
    (∀ b, (simplicialRightConeDiagram.app Two ≫ q).app _ (two b) =
      spaces.ofKan (discreteKan (A b))) ∧
    ∀ χ : (SSet.uliftFunctor.{2, 1}).obj spaces.{0} ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint spaces.{0} 1) χ →
      IsColimitDiagram (IndAmbient.liftCone.{1, 2} q ≫ χ) := by
  let d : Two ⟶ spaces.{0} := discreteDiagram fun b ↦ spaces.ofKan (discreteKan (A b.down))
  obtain ⟨q, hd, hq⟩ := spacesTopos.admitsSmallColimits d
  refine ⟨q, hq, fun b ↦ ?_, fun χ hχ ↦ ?_⟩
  · exact (congrArg (fun g ↦ g.app _ (two b)) hd).trans (discreteDiagram_app_zero _ _)
  · have : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{2, 1}).obj Two) :=
      IndAmbient.small_lift.{1, 2, 0} Two
    exact preservesSmallColimits_classifier hχ _
      ((IndAmbient.isColimitDiagram_liftCone_iff.{1, 2} q).2 hq)

end
