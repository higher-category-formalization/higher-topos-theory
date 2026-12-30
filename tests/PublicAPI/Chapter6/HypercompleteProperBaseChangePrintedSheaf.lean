module

import HigherToposTheory

-- HypercompleteProperBaseChangePrintedSheaf (literal printed sheaf for HTT Counterexample 6.5.4.2)
example : List Lean.Name := [
  ``HigherToposTheory.PrintedProperBaseChange.printedOpenMinus,
  ``HigherToposTheory.PrintedProperBaseChange.printedOpenPlus,
  ``HigherToposTheory.PrintedProperBaseChange.mem_printedOpenMinus_iff,
  ``HigherToposTheory.PrintedProperBaseChange.mem_printedOpenPlus_iff,
  ``HigherToposTheory.PrintedProperBaseChange.printedPresheafStage,
  ``HigherToposTheory.PrintedProperBaseChange.printedPresheafHalf,
  ``HigherToposTheory.PrintedProperBaseChange.printedPresheaf,
  ``HigherToposTheory.PrintedProperBaseChange.isCofibrant_printedPresheafStage,
  ``HigherToposTheory.PrintedProperBaseChange.isCofibrant_printedPresheaf,
  ``HigherToposTheory.PrintedProperBaseChange.printedSheafStage,
  ``HigherToposTheory.PrintedProperBaseChange.printedSheafHalf,
  ``HigherToposTheory.PrintedProperBaseChange.printedSheaf,
  ``HigherToposTheory.PrintedProperBaseChange.isInitial_printedSheafStage_zero,
  ``HigherToposTheory.PrintedProperBaseChange.isPushoutSquare_printedSheafHalf,
  ``HigherToposTheory.PrintedProperBaseChange.isPushoutSquare_printedSheafStage,
  ``HigherToposTheory.PrintedProperBaseChange.isColimitDiagram_printedSheaf,
  ``HigherToposTheory.PrintedProperBaseChange.isNConnective_top_sheafInverseImage_printedSheaf,
  ``HigherToposTheory.PrintedProperBaseChange.isEmpty_sheafSections_of_isNConnective_printedSheaf,
  ``HigherToposTheory.PrintedProperBaseChange.printedSheafHypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.mem_hypercompletion_printedSheafHypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.exists_isNConnective_top_printedSheaf_hypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.isEmpty_sheafSections_printedSheafHypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.isNConnective_top_sheafInverseImage_printedSheafHypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion,
  ``HigherToposTheory.PrintedProperBaseChange.exists_hypercomplete_baseChange_not_isIso_at_printedSheaf,
  ``HigherToposTheory.PrintedProperBaseChange.not_isIso_pushPullTransform_hypercompleteProperBaseChange_app_printedSheaf]
