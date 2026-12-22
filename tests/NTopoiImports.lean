module

import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import HigherToposTheory.Chapter6.NTopoi
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.TruncatedPresheafColimits

open HigherToposTheory

example : List Lean.Name :=
  [``IsNTopos, ``IsNTopos.quasicategory, ``IsNTopos.of_categoricalEquivalences,
    ``isNTopos_iff_of_categoricalEquivalences, ``IsNTopos.admitsFiniteColimits_op,
    ``IsNTopos.isTruncatedObject, ``IsNTopos.exists_isNCategory,
    ``IsInfinityTopos.isNTopos_truncatedObjects, ``IsInfinityTopos.isNTopos_of_equivalence,
    ``IsNTopos.truncatedObjects_of_le, ``isNTopos_truncatedPresheaves,
    ``isNTopos_zero_iff_isLiteralZeroTopos]

example : List Lean.Name :=
  [``IsQuasicategoryLeftAdjoint.restrict_fullSubcategories,
    ``isFullyFaithful_restrict_fullSubcategories,
    ``IsQuasicategoryLeftAdjoint.restrict_truncatedObjects, ``truncatedObjectsTruncatedIso,
    ``IsKappaContinuousOfSize.restrict_truncatedObjects, ``isTruncatedObject_uliftFunctor_iff,
    ``PresheafAmbient.truncatedClosedUnderFilteredColimits,
    ``PresheafAmbient.admitsFiniteColimits_op_presheaves,
    ``PresheafAmbient.exists_colimitDiagram_presheaves_of_small]
