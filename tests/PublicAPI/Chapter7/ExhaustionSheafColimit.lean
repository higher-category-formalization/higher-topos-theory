module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.ExhaustionSheafColimit`
-/

example : List Lean.Name :=
  [ ``HigherToposTheory.ExhaustionSheafColimit.interiorStage
  , ``HigherToposTheory.ExhaustionSheafColimit.monotone_interiorStage
  , ``HigherToposTheory.ExhaustionSheafColimit.iUnion_interiorStage
  , ``HigherToposTheory.ExhaustionSheafColimit.isOpen_iff_preimage_of_subset_interior_succ
  , ``HigherToposTheory.ExhaustionSheafColimit.nonempty_isColimit_subsetTowerCocone_of_subset_interior_succ
  , ``HigherToposTheory.ExhaustionSheafColimit.restrictionOrderIso_of_subset_interior_succ
  , ``HigherToposTheory.ExhaustionSheafColimit.interleavedExhaustion
  , ``HigherToposTheory.ExhaustionSheafColimit.interleavedExhaustion_even
  , ``HigherToposTheory.ExhaustionSheafColimit.interleavedExhaustion_odd
  , ``HigherToposTheory.ExhaustionSheafColimit.monotone_interleavedExhaustion
  , ``HigherToposTheory.ExhaustionSheafColimit.uliftMonotoneFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.isCofinal_nerveMap_monotone_unbounded
  , ``HigherToposTheory.ExhaustionSheafColimit.evenNatFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.oddNatFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.isCofinal_nerveMap_evenNatFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.isCofinal_nerveMap_oddNatFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.TowerCoconePoset
  , ``HigherToposTheory.ExhaustionSheafColimit.towerCoconeIncl
  , ``HigherToposTheory.ExhaustionSheafColimit.towerCoconeInPoset
  , ``HigherToposTheory.ExhaustionSheafColimit.coconeJoinFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.nerveRightCone
  , ``HigherToposTheory.ExhaustionSheafColimit.directImageCoconeObj
  , ``HigherToposTheory.ExhaustionSheafColimit.directImageCoconeMap
  , ``HigherToposTheory.ExhaustionSheafColimit.directImageCoconeFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.sheafDirectImageTowerCoconeCatInf
  , ``HigherToposTheory.ExhaustionSheafColimit.range_directImageCocone_le_rTop
  , ``HigherToposTheory.ExhaustionSheafColimit.sheafDirectImageTowerCocone
  , ``HigherToposTheory.ExhaustionSheafColimit.sheafDirectImageTowerCocone_ι
  , ``HigherToposTheory.ExhaustionSheafColimit.isColimitDiagram_sheafDirectImageTowerCocone_iff_interior
  , ``HigherToposTheory.ExhaustionSheafColimit.isColimitDiagram_sheafDirectImageTowerCoconeCatInf_iff_interior
  , ``HigherToposTheory.ExhaustionSheafColimit.isIso_nerveLeftCone_towerConeInPoset
  , ``HigherToposTheory.ExhaustionSheafColimit.towerConePosetIso
  , ``HigherToposTheory.ExhaustionSheafColimit.conePosetReindex
  , ``HigherToposTheory.ExhaustionSheafColimit.evenConeFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.oddConeFunctor
  , ``HigherToposTheory.ExhaustionSheafColimit.cellSimplex
  , ``HigherToposTheory.ExhaustionSheafColimit.evenStep2Simplex
  , ``HigherToposTheory.ExhaustionSheafColimit.exists_extension_of_interleavedConeSub
  , ``HigherToposTheory.ExhaustionSheafColimit.isLTopMorphism_sheafPullback
  , ``HigherToposTheory.ExhaustionSheafColimit.exists_isLimitDiagram_exhaustionSheafCone_LTop ]
