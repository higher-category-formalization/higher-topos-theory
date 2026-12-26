module

import HigherToposTheory

open HigherToposTheory

-- CompactLocalClassifiers (HTT Proposition 6.1.6.7)
example : List Lean.Name :=
  [``relativelyKappaCompactLocalClass,
    ``IsPullbackClosedCompactObjects,
    ``RelativeCompactCartesianPushoutHypothesis,
    ``isPullbackStableArrowClass_relativelyKappaCompactLocalClass,
    ``isRelativelyKappaCompact_of_compactEndpoints_of_pullbackClosed,
    ``isPullbackClosedCompactObjects_of_sharp,
    ``exists_regular_pullbackClosed_above,
    ``isRelativelyKappaCompact_of_cartesianColimit_compactTargets,
    ``isStableUnderSmallCoproducts_relativelyKappaCompactLocalClass,
    ``isEssentiallySmallQuasicategory_arrowClassFixedTargetSlice_relativelyKappaCompact,
    ``isEssentiallySmallQuasicategory_arrowClassSlice_relativelyKappaCompact,
    ``isStableUnderCartesianArrowPushouts_relativelyKappaCompactLocalClass,
    ``isLocalMorphismClass_relativelyKappaCompactLocalClass,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_of_pullbackClosed,
    ``exists_classifyingObject_relativelyKappaCompactLocalClass_above,
    ``exists_threshold_for_all_sharp_relativelyKappaCompactLocalClass,
    ``isKappaCompactObject_apexSource_of_cartesianColimit_compactTargets]
