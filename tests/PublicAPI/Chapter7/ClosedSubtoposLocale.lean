module

import HigherToposTheory

-- ClosedSubtoposLocale (HTT Corollary 7.3.2.9)
example : List Lean.Name :=
  [``HigherToposTheory.closedComplementLocaleOrderIso,
    ``HigherToposTheory.closedComplementLocaleOrderIso_apply,
    ``HigherToposTheory.subterminalClass_surjective,
    ``HigherToposTheory.orderIsoIci,
    ``HigherToposTheory.orderIsoIci_apply_val,
    ``HigherToposTheory.IsInfinityTopos.closedComplement_locale,
    ``HigherToposTheory.IsInfinityTopos.exists_isTopologicalLocalization_closedComplement,
    ``HigherToposTheory.IsLocalic.closedComplement_zeroLocalic_locale,
    ``HigherToposTheory.IsLocalic.closedComplement_zeroLocalic]
