import HigherToposTheory

open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

example : List Lean.Name :=
  [``ClassicalProDual, ``classicalProTest,
   ``classicalProObject, ``classicalProEvaluation,
   ``classicalProEvaluation_iso, ``testHom,
   ``actualClassicalTestMap, ``connectedClassicalTestMap,
   ``actualClassicalRepresentedTestsRestriction_testMap, ``connectedToActualClassicalColimit_testMap,
   ``liftTestTypes, ``classicalProRadial,
   ``classicalProEvaluation_iso_inv_leg, ``classicalProRadial_testMap,
   ``classicalProEvaluation_iso_testMap, ``kanTestToHomotopy,
   ``actualClassicalColimitEvaluation, ``classicalProEvaluationIso]
