module

import Examples.UniversalColimits
import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.CechShiftedSquares

/-! Witnesses for the shifted squares of a Čech nerve. The first example works in any
quasicategory. The second uses the terminal quasicategory, which has pullbacks and universal
colimits of every shape. The helpers for the terminal quasicategory are private declarations of
`Examples/ColimitTransformations` and `Examples/UniversalColimits`, reached through `import all`.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- The constant augmented simplicial object at a vertex is a Čech nerve, so each of its shifted
squares is a pullback. -/
example {C : SSet.{0}} [C.Quasicategory] (x : C _⦋0⦌) (n : ℕ) :
    IsCartesianEdge (arrowEndpoint C 1)
      (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋n⦌))) ≫
        AugmentedSimplicialObjectIn.decalageTransformation (SSet.const x)) :=
  AugmentedSimplicialObjectIn.isCartesianEdge_decalageTransformation_of_isCechNerve
    (isCechNerve_const x) n

/-- In the terminal quasicategory, every diagram `U• → V → X` whose outer cone is the constant
Čech nerve meets the hypotheses of HTT Proposition 6.2.3.4, with no hypothesis on the shifted
squares. -/
example (Φ : simplicialJoin (simplicialJoin (simplexCategoryNerve.{0}).op (Δ[0] : SSet.{0}))
      (Δ[0] : SSet.{0}) ⟶ Δ[0]) :
    IsTruncatedObject (-1) (CechTruncation.apex Φ) := by
  let x : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  exact (CechTruncation.isTruncation_of_isCechNerveOf
    (hasUniversalColimitsOfShape_point _) exists_isInfinityColimit_point
    (isCechNerveOf_const x) (isColimitDiagram_of_isTerminal stdSimplex.isTerminalObj₀ _)
    (stdSimplex.isTerminalObj₀.hom_ext _ _)).1

end

end HigherToposTheory.Examples
