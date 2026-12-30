module

import HigherToposTheory

open HigherToposTheory.EnrichedFunctorCategory

example : List Lean.Name :=
  [``isMonoidalModelCategory_of_isExcellent,
   ``isCombinatorialModelCategory_of_isExcellent,
   ``isModelCompatible_selfEnrichedTensors,
   ``homTestRestriction_eq_restriction,
   ``isHomotopyRightKan_symm_iff,
   ``HasInjectiveClasses.fibrations_eq,
   ``isHomotopyRightKan_iff_of_hasInjectiveClasses,
   ``isFibrant_projective_iff,
   ``exists_injectiveEnrichedDiagramModel_of_combinatorial,
   ``exists_projectiveEnrichedDiagramModel_of_combinatorial,
   ``canonicalInjectiveDiagramModel,
   ``canonicalInjectiveDiagramModel_hasInjectiveClasses,
   ``canonicalInjectiveDiagramModel_fibrations,
   ``canonicalInjectiveDiagramModel_isCombinatorial,
   ``canonicalProjectiveDiagramModel,
   ``canonicalProjectiveDiagramModel_fibrations,
   ``canonicalProjectiveDiagramModel_isFibrant_iff,
   ``restriction_isLeftAdjoint_of_combinatorial,
   ``canonicalExtensionRight,
   ``canonicalExtensionRightAdjunction,
   ``canonicalExtensionRight_eq_extensionRight,
   ``canonicalExtensionRightAdjunction_eq_extensionRightAdjunction,
   ``representedHomKanMap,
   ``representedHomKanMap_eq,
   ``representedHomKanIso_extensionRight_homEquiv,
   ``isHomotopyRightKan_tfae_canonical_of_hasInjectiveClasses,
   ``isHomotopyRightKan_tfae_canonical_general,
   ``isHomotopyRightKan_tfae_canonical,
   ``isHomotopyRightKan_tfae_canonical_exists_replacement]
