module

import HigherToposTheory

open HigherToposTheory

example : List Lean.Name := [
  ``StrictLocalLifting.StrictLocalAcyclic.isLocalEquivalence,
  ``LocalModelStructure.strictBifibrantArrow_inclusion,
  ``HypercoverFiniteRefinement.hypercover_isLocalEquivalence,
  ``HypercoverFiniteRefinement.exists_fibrantAugmentation,
  ``HypercoverFiniteRefinement.exists_hypercompletionAugmentation,
  ``HypercoverFiniteRefinement.compare_sheafification_hypercompletion]
