module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.LocalModelStructure.SieveInclusionEdges`.
-/

example : List Lean.Name := [
  ``HigherToposTheory.LocalModelStructure.sieveSimplicialPresheaf,
  ``HigherToposTheory.LocalModelStructure.representableSimplicialPresheaf,
  ``HigherToposTheory.LocalModelStructure.sieveSimplicialInclusion,
  ``HigherToposTheory.LocalModelStructure.isLocalEquivalence_sieveSimplicialInclusion,
  ``HigherToposTheory.LocalModelStructure.isCofibrant_injective,
  ``HigherToposTheory.LocalModelStructure.isFibrant_constantSimplicialPresheaf,
  ``HigherToposTheory.LocalModelStructure.bifibrantFor_constantSimplicialPresheaf,
  ``HigherToposTheory.LocalModelStructure.sieveSimplex,
  ``HigherToposTheory.LocalModelStructure.sieveEdge,
  ``HigherToposTheory.LocalModelStructure.simplexPresheafMap_sieveSimplex,
  ``HigherToposTheory.LocalModelStructure.sieveEdge_mem_localEquivalenceEdges,
  ``HigherToposTheory.LocalModelStructure.exists_categoricalEquivalence_hypercompletion_localModel_sieve]
