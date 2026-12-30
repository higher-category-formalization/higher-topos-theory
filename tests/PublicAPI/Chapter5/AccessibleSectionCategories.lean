module

import HigherToposTheory

-- AccessibleSectionCategories (HTT Corollary 5.4.7.17, conditional; Remark 5.4.7.13)
example : List Lean.Name := [
  ``HigherToposTheory.arrowEvaluation_eq_evalAtVertex,
  ``HigherToposTheory.LiteralAccessibleProductsStatement,
  ``HigherToposTheory.LiteralAccessibleJoyalPullbackStatement,
  ``HigherToposTheory.LiteralAccessibleTowerStatement,
  ``HigherToposTheory.LiteralAccessibleArrowStatement,
  ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessible.quasicategory,
  ``HigherToposTheory.AccessibleFunctorsDefinition.IsAccessibleFunctor.quasicategory_codomain,
  ``HigherToposTheory.isColimitDiagram_arrow_iff,
  ``HigherToposTheory.isAccessibleFunctor_arrow_iff,
  ``HigherToposTheory.accessibleCatSubcategory,
  ``HigherToposTheory.AccessibleSectionsStatement,
  ``HigherToposTheory.accessibleSectionsStatement_of_inputs,
  ``HigherToposTheory.literalAccessibleProductsStatement]
