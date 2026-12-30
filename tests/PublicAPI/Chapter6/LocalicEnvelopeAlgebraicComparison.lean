module

import HigherToposTheory

-- LocalicEnvelopeAlgebraicComparison (HTT Remark 6.3.6.9 wired to 6.4.5.7/6.4.5.8)
example : List Lean.Name :=
  [``HigherToposTheory.IsLocalic.of_le,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.isLocalic_of_infinityLocalicComparison,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.isNLocalic_of_localicComparison,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_localicEnvelopeMorphism,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_nLocalicEnvelopePushforward,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.categoricalEquivalences_of_isLocalic_both,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_satisfiesCorollary6367,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_le_two,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_of_hasGerbeDelooping,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic,
    ``HigherToposTheory.LocalicEnvelopeAlgebraicComparison.exists_twoLocalicEnvelopeMorphism_isAlgebraic_of_isLocalic_unconditional]
