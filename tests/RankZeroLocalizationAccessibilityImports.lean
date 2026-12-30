module

import HigherToposTheory.Chapter6.RankZeroLocalizationAccessibility

/-!
# Import and public API surface check for `RankZeroLocalizationAccessibility`
-/

namespace RankZeroLocalizationAccessibilityImportsTest

open HigherToposTheory

/-- Complete public declaration list of `HigherToposTheory.Chapter6.RankZeroLocalizationAccessibility`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``hasKappaFilteredColimits_of_smallPoset
  , ``isKappaContinuous_of_smallPoset
  , ``isSmallKappaContinuous_of_smallPoset
  , ``isKappaContinuousOfSize_of_smallPoset
  , ``subterminalFunctor_isKappaContinuous
  , ``subterminalEndofunctor_isKappaContinuous
  , ``subterminalFunctor_isSmallKappaContinuous
  , ``subterminalFunctor_isKappaContinuousOfSize
  , ``exists_regular_cardinal_subterminalFunctor_isKappaContinuous
  , ``exists_isSmallKappaContinuous_subterminalLocalization
  , ``isLiteralZeroTopos_of_leftExactLocalization
  , ``isLiteralZeroTopos_iff_exists_leftExactLocalization
  , ``subterminalPresheavesAmbientIso
  , ``subterminalPresheavesAmbientIso_hom_ι
  , ``subterminalPresheavesAmbientIso_hom_ι_assoc
  , ``rankZeroPresheavesAmbientIso
  , ``rankZeroPresheavesAmbientIso_hom_ι
  , ``rankZeroPresheavesAmbientIso_hom_ι_assoc
  , ``rankZeroPresheavesULiftIso
  , ``rankZeroPresheavesULiftIso_hom_app_val
  , ``rankZeroPresheavesSupportMap
  , ``rankZeroPresheavesSupportMap_vertex
  , ``rankZeroPresheavesSupportMap_categoricalEquivalence
  , ``rankZeroFunctor_isKappaContinuous
  , ``rankZeroEndofunctor_isKappaContinuous
  , ``rankZeroFunctor_isSmallKappaContinuous
  , ``rankZeroFunctor_isKappaContinuousOfSize
  , ``rankZeroEndofunctor_isKappaContinuousOfSize
  , ``exists_regular_cardinal_rankZeroFunctor_isKappaContinuousOfSize
  , ``exists_isKappaContinuousOfSize_rankZeroLocalization
  , ``isNTopos_zero_of_leftExactLocalization
  , ``isNTopos_zero_iff_exists_leftExactLocalization
  ]

theorem exportedDeclarations_length : exportedDeclarations.length = 32 := rfl

end RankZeroLocalizationAccessibilityImportsTest
