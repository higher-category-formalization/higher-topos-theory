module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.Assembly

/-! HTT Lemma 6.5.3.9 and the three assertions of its induction step are available from the
assembly module. -/

open HigherToposTheory.CoskeletalHypercoverEffectivity

example : List Lean.Name :=
  [``exists_finalGeometricRealization_of_coskeletal_hypercover,
    ``exists_finalGeometricRealization_of_degreewiseMatchingComparison,
    ``isEffectiveEpimorphism_raisedComponent, ``isIso_raisedComponent_of_lt_succ,
    ``predecessor_isHypercover, ``isEffectiveEpimorphism_matchingMap_cosk_high,
    ``isIso_unitAt_cosk_of_le, ``effectiveEpimorphism_iff_of_unitNormalization,
    ``effectiveEpimorphism_iff_of_precomp_equivalence,
    ``FiniteMatchingComparison.isEffectiveEpimorphism_map_evalAtVertex_iff,
    ``FiniteMatchingComparison.literalTruncation_comp_diagram,
    ``FiniteMatchingComparison.range_literalTruncation_le]
