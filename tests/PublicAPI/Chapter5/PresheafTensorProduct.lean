import HigherToposTheory

open HigherToposTheory.PresheafTensorProduct

example : List Lean.Name := [
  ``HigherToposTheory.selfEnrichmentTensorIso_pre,
  ``HigherToposTheory.selfEnrichmentTensorIso_pre_inv,
  ``source,
  ``funL_presheaves_eq,
  ``funLYonedaRestriction,
  ``categoricalEquivalences_funLYonedaRestriction,
  ``bifunctorRestriction,
  ``bifunctorRestriction_vertex,
  ``bifunctorRestriction_eq,
  ``categoricalEquivalences_bifunctorRestriction,
  ``sourceTensorIso,
  ``tensorYoneda,
  ``exists_tensorBifunctor,
  ``preservesSmallColimitsSeparately_comp,
  ``tensorPrecomp,
  ``tensorPrecomp_ι,
  ``tensorPrecomp_ι_assoc,
  ``tensorPrecomp_vertex,
  ``categoricalEquivalences_tensorPrecomp,
  ``exists_universal_tensorBifunctor]
