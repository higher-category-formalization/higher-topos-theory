module

import HigherToposTheory

open HigherToposTheory

-- HTT Proposition 6.1.6.7 and Theorem 6.1.6.8 without hypotheses
example : List Lean.Name :=
  [``relativeCompactCartesianPushoutHypothesis_of_isKappaAccessible,
    ``arrowClassLocalityPreservesLimits_relativelyKappaCompactLocalClass,
    ``isLocalMorphismClass_relativelyKappaCompactLocalClass_of_pullbackClosed,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_of_presentable,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_above_of_presentable,
    ``exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass_of_presentable,
    ``IsInfinityTopos.exists_sharpRelativelyCompactClassifiers_of_presentable,
    ``isInfinityTopos_iff_universal_and_sharpRelativelyCompactClassifiers_of_presentable,
    ``IsInfinityTopos.exists_isPullbackClosedCompactObjects_threshold,
    ``IsInfinityTopos.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold,
    ``IsInfinityTopos.exists_relativelyCompactClassifiers,
    ``isInfinityTopos_iff_universal_and_relativelyCompactClassifiers,
    ``relativeCompactCartesianPushoutHypothesis_of_le,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_threshold]
