module

import HigherToposTheory.Chapter3.EnrichedModel.SquareZeroReflection

open CategoryTheory HomotopicalAlgebra
open HigherToposTheory.EnrichedModel HigherToposTheory.SquareZeroCofibrancy
open scoped HigherToposTheory.SquareZeroCofibrancy

-- The fold object maps to a cofibrant set, although its initial map fails to be a cofibration.
example : IsCofibrant (degreeZeroProjection.obj foldObject.{0}) ∧ ¬ IsCofibrant foldObject.{0} :=
  ⟨type_allCofibrant _, fold_not_cofibrant⟩

-- The point-set criterion also gives an equivalence of homotopy categories.
example : degreeZeroProjectionAdjunction_isQuillenAdjunction.{0}.leftDerived.IsEquivalence :=
  degreeZeroProjectionAdjunction_isQuillenAdjunction.left_isEquivalence_iff_criterion.2
    degreeZeroProjection_weakEquivalenceCriterion

-- In each model strict inversion of an already invertible edge gives an enriched weak equivalence.
example :
    letI := satisfiesAxiomsOneToFour_counterexample.{0}.preservesColimit_empty_tensorLeft
    letI := satisfiesAxiomsOneToFour_counterexample.{0}.preservesColimit_empty_tensorRight
    InvertibilityHypothesis (Type 0) ∧ InvertibilityHypothesis Counterexample.{0} ∧
      ¬ IsExcellentModelCategory Counterexample.{0} :=
  ⟨invertibilityHypothesis_type, invertibilityHypothesis_counterexample,
    not_isExcellentModelCategory_of_monoidalLeftQuillenEquivalence.2.2.2.2⟩
