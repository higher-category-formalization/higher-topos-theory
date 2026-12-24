module

import HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
Import and universe-instantiation regression for
[HTT Remark 5.1.6.1, printed p. 328](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=346).

A `module` import of `HigherToposTheory.Chapter5.PrintedYonedaMapping` exposes the
corepresented functor `j ≫ evₓ` at an arbitrary large simplicial set `A : SSet.{u + 1}`
(with no quasicategory or local-smallness assumption), fixing the codomain to the
larger ∞-category of spaces `spaces.{u + 1}` and identifying both the composite and
its parameterized right-mapping-space families with the fixed-source enriched Hom nerve.
-/

open CategoryTheory EnrichedCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``printedYonedaEmbedding,
  ``printedYonedaEvaluationVertex,
  ``printedYonedaEvaluationLabel,
  ``printedYonedaEmbedding_evaluation,
  ``printedYonedaRightMappingFamily_evaluation,
  ``printedYonedaEvaluationLabel_obj]

-- Instantiated at `A : SSet.{u + 1}` with codomain fixed to `spaces.{u + 1}`,
-- the literal composite `j ≫ evₓ` agrees with the realization–singular unit
-- followed by the fixed-source enriched Hom nerve, and evaluates on vertices to
-- the `(u + 1)`-sized enriched Hom space.
example (A : SSet.{u + 1}) (x y : A _⦋0⦌) :
    let jx : SSet.uliftFunctor.{u + 2, u + 1}.obj A ⟶ spaces.{u + 1} :=
      printedYonedaEmbedding.{u + 1} A ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1}
    jx =
      SSet.uliftFunctor.{u + 2, u + 1}.map
          (topologicalCoherentRealizationAdjunction.unit.app A) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel x) ∧
    ((printedYonedaEvaluationLabel x).obj (printedYonedaObject y)).obj =
      (printedYonedaObject x ⟶[SSet.{u + 1}] printedYonedaObject y) :=
  ⟨printedYonedaEmbedding_evaluation.{u + 1} x,
    printedYonedaEvaluationLabel_obj.{u + 1} x (printedYonedaObject y)⟩

-- Parameterized right-mapping-space families evaluate through the same composite
-- into `spaces.{u + 1}` for arbitrary `A : SSet.{u + 1}` and parameter `T : SSet.{u + 2}`.
example (A : SSet.{u + 1}) (x : A _⦋0⦌) {T : SSet.{u + 2}}
    (a b : (SSet.uliftFunctor.{u + 2, u + 1}.obj A) _⦋0⦌)
    (f : T ⟶ rightMappingSpace a b) :
    (rightMappingSpaceHomEquiv T
      ((printedYonedaEmbedding.{u + 1} A).app (op ⦋0⦌) a)
      ((printedYonedaEmbedding.{u + 1} A).app (op ⦋0⦌) b)
      (f ≫ rightMappingSpaceMap (printedYonedaEmbedding.{u + 1} A) a b)).val ≫
        evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1} =
      (rightMappingSpaceHomEquiv T a b f).val ≫
        (printedYonedaEmbedding.{u + 1} A ≫
          evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u + 1}) := by
  rw [printedYonedaRightMappingFamily_evaluation.{u + 1},
    ← printedYonedaEmbedding_evaluation.{u + 1}]
