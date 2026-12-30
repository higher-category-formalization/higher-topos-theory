module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 6.4.5.7 (Hub #4244)
example : List Lean.Name :=
  [``geometricPrecomp_comp_geometricPostcomp,
    ``geometricPrecomp_comp_truncationRestriction,
    ``truncationRestriction_comp_truncationRestriction,
    ``geometricPrecomp_localicComparison,
    ``categoricalEquivalences_localicComparison_iff,
    ``IsNTopos.hasLocalicEnvelope]

-- HTT Proposition 6.4.5.7 for n = ∞
example : List Lean.Name :=
  [``infinityLocalicComparison,
    ``HasInfinityLocalicEnvelope,
    ``IsNTopos.hasInfinityLocalicEnvelope]
