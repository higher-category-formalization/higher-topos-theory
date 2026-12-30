module

import HigherToposTheory.Chapter6.LocalicTopoi

open HigherToposTheory

example : List Lean.Name :=
  [``IsGeometricPushforward, ``geometricMorphisms, ``functionSpaceVertexEquiv_mem_geometricMorphisms,
    ``isGeometricPushforward_iff_isGeometricMorphism,
    ``isGeometricPushforward_iff_exists_geometricMorphism,
    ``functionSpaceVertexEquiv_functorOfVertex, ``functorOfVertex_eq_functionSpaceVertexEquiv_symm,
    ``functorOfVertex_geometricVertex,
    ``isGeometricPushforward_vertex, ``geometricVertex,
    ``isGeometricPushforward_of_categoricalEquivalences, ``IsGeometricPushforward.comp,
    ``geometricPrecomp, ``geometricPrecomp_ι, ``geometricPrecomp_comp, ``geometricPrecomp_id,
    ``isIso_geometricPrecomp, ``geometricPostcomp, ``geometricPostcomp_ι,
    ``IsGeometricPushforward.isTruncatedObject_map,
    ``IsGeometricPushforward.restrict_truncatedObjects, ``truncationRestriction,
    ``truncationRestriction_ι_map, ``truncationRestriction_vertex,
    ``LocalicRestrictionEquivalence, ``localicComparison, ``HasLocalicEnvelope,
    ``IsNTopos.isIso_truncatedObjects_ι, ``IsNTopos.hasLocalicEnvelope_self,
    ``geometricPostcomp_comp, ``geometricPostcomp_id, ``isIso_geometricPostcomp,
    ``IsNLocalic, ``IsLocalic, ``IsLocalic.isInfinityTopos, ``IsNLocalic.isNTopos,
    ``IsNTopos.categoricalEquivalences_truncationRestriction, ``IsNTopos.isNLocalic_self]

-- `geometricMorphisms` is an alias of `ClosedComplementSubtopos.geometricMorphisms`, so opening
-- both namespaces is not ambiguous.
section
open HigherToposTheory.ClosedComplementSubtopos

example (X Y : SSet) : geometricMorphisms X Y = ClosedComplementSubtopos.geometricMorphisms X Y :=
  rfl

end
