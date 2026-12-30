module

import HigherToposTheory

open HigherToposTheory

-- The unit of the constant sheaf on spaces with finite neighbourhoods
example : List Lean.Name := [
  ``FiniteAlexandrovConstantSheafUnit.isIso_unit_comp_leg,
  ``FiniteAlexandrovConstantSheafUnit.presheafLegHomotopy,
  ``FiniteAlexandrovConstantSheafUnit.sheafLegHomotopy,
  ``FiniteAlexandrovConstantSheafUnit.sheafLeg,
  ``FiniteAlexandrovConstantSheafUnit.isIso_unit_comp_sheafLeg,
  ``FiniteAlexandrovConstantSheafUnit.smallestShape,
  ``FiniteAlexandrovConstantSheafUnit.smallestInclusion,
  ``FiniteAlexandrovConstantSheafUnit.smallestCone,
  ``FiniteAlexandrovConstantSheafUnit.smallestCone_point,
  ``FiniteAlexandrovConstantSheafUnit.smallestCone_base,
  ``FiniteAlexandrovConstantSheafUnit.isLimitDiagram_smallestCone,
  ``FiniteAlexandrovConstantSheafUnit.topCounitHomotopy,
  ``FiniteAlexandrovConstantSheafUnit.counitEdge,
  ``FiniteAlexandrovConstantSheafUnit.unitDiagramMap,
  ``FiniteAlexandrovConstantSheafUnit.unitComparison,
  ``FiniteAlexandrovConstantSheafUnit.isIso_unitComparison,
  ``FiniteAlexandrovConstantSheafUnit.small_smallestShape,
  ``FiniteAlexandrovConstantSheafUnit.smallestLimitingCone,
  ``FiniteAlexandrovConstantSheafUnit.unitApexIso,
  ``FiniteAlexandrovConstantSheafUnit.constantSheafComponentsEquiv,
  ``FiniteAlexandrovConstantSheafUnit.alexandrovComponentsEquiv,
  ``FiniteAlexandrovConstantSheafUnit.crownClassesEquiv,
  ``FiniteAlexandrovConstantSheafUnit.crownComponentsEquiv,
  ``FiniteAlexandrovConstantSheafUnit.crownComponentsEquiv_apply,
  ``FiniteAlexandrovConstantSheafUnit.crownComponentsEquiv_symm,
  ``FiniteAlexandrovConstantSheafUnit.crownComponentsEquiv_symm_false_ne_true,
  ``FiniteAlexandrovSheafShape.topUnit,
  ``FiniteAlexandrovSheafShape.topUnit_component_yoneda,
  ``FiniteAlexandrovSheafShape.topUnit_isUnit]
