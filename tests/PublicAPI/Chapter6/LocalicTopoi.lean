module

import HigherToposTheory

-- LocalicTopoi (HTT Definition 6.4.5.8)
example : List Lean.Name :=
  [``HigherToposTheory.exists_lift_ihom_fullSubcategory,
    ``HigherToposTheory.geometricPostcomp_comp,
    ``HigherToposTheory.geometricPostcomp_id,
    ``HigherToposTheory.isIso_geometricPostcomp,
    ``HigherToposTheory.IsNLocalic,
    ``HigherToposTheory.IsLocalic,
    ``HigherToposTheory.IsLocalic.isInfinityTopos,
    ``HigherToposTheory.IsNLocalic.isNTopos,
    ``HigherToposTheory.IsNTopos.categoricalEquivalences_truncationRestriction,
    ``HigherToposTheory.IsNTopos.isNLocalic_self
]
