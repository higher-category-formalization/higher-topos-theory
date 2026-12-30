module

import HigherToposTheory

open HigherToposTheory.UnboundedCocompletionObstruction

-- Unbounded shape classes and obstruction to HTT Corollary 5.3.6.10
example : List Lean.Name := [
  ``FinInj,
  ``BoundedInj,
  ``BoundedInj.Hom,
  ``BoundedInj.ofSetHom,
  ``BoundedInj.ofSetHom_ext,
  ``BoundedInj.toTop,
  ``BoundedInj.card_eq_of_iso,
  ``BoundedInj.hasColimit_of_isFiltered,
  ``BoundedInj.admitsColimitsIndexedBy_filtered,
  ``finInjToBoundedInj,
  ``finsetDiagram,
  ``isFiltered_nerve_finset,
  ``exists_colimit_finsetDiagram,
  ``not_exists_extension_of_finInj,
  ``not_exists_isFreeCocompletion_finInj,
  ``not_exists_leftAdjoint_catInfinityColimitInclusion_of_filtered,
  ``not_exists_leftAdjoint_catInfinityColimitInclusion_filtered,
  ``subsingleton_hom_of_admitsAllCoproducts,
  ``subsingleton_hom_of_admitsAllColimits]
