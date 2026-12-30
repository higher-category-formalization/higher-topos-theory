module

import HigherToposTheory

/-!
# Root-import public API check for `HigherToposTheory.Chapter6.HilbertCubeDerivedProperBaseChange`
-/

namespace HilbertCubeDerivedProperBaseChangePublicAPITest

open HigherToposTheory.HilbertCubeDerivedProperBaseChange

example : List Lean.Name :=
  [``HilbertCubeTop,
   ``IntervalTop,
   ``HilbertCubeTotal,
   ``HilbertCubePoint,
   ``hilbertCubeProj,
   ``hilbertCubeZeroIncl,
   ``hilbertCubeFiberProj,
   ``hilbertCubeFiberIncl,
   ``hilbertCubeSquare_comm,
   ``isProperMap_hilbertCubeProj,
   ``isProperMap_hilbertCubeFiberProj,
   ``isClosedEmbedding_hilbertCubeZeroIncl,
   ``isClosedEmbedding_hilbertCubeFiberIncl,
   ``isPullback_hilbertCubeSquare,
   ``hilbertCubeCounterexampleComplex,
   ``instIsKInjective_hilbertCubeCounterexampleComplex,
   ``derivedCategory_Q_hilbertCubeCounterexampleComplex_eq_cubicalProductModel,
   ``acyclic_pullback_hilbertCubeFiberIncl_counterexampleComplex,
   ``isZero_derivedPullback_hilbertCubeFiberIncl_counterexampleComplex,
   ``not_exactAt_zero_stalk_pushforward_hilbertCubeProj_counterexampleComplex,
   ``not_isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_counterexampleComplex,
   ``isEmpty_iso_hilbertCube_derivedPullback_zeroIncl_pushforward_zero,
   ``isEmpty_iso_hilbertCube_derivedBaseChange_sides,
   ``not_isIso_hilbertCube_derivedBaseChangeMate_app,
   ``not_isIso_hilbertCube_derivedBaseChangeMate,
   ``hilbertCubeStageComplex,
   ``instIsKInjective_hilbertCubeStageComplex,
   ``instIsStrictlyGE_hilbertCubeStageComplex,
   ``isZero_derivedPullback_hilbertCubeFiberIncl_stage,
   ``isZero_derivedPullback_hilbertCubeZeroIncl_pushforward_stage,
   ``isIso_hilbertCube_derivedBaseChangeMate_stage,
   ``isIso_cubicalGlobalMate_stage,
   ``isIso_derivedBaseChangeMate_pushforward_of_isInducing,
   ``hilbertCubeFiberSkyscraper,
   ``instIsStrictlyGE_hilbertCubeFiberSkyscraper,
   ``instIsKInjective_hilbertCubeFiberSkyscraper,
   ``iso_hilbertCube_derivedBaseChange_sides_fiberSkyscraper,
   ``isIso_hilbertCube_derivedBaseChangeMate_fiberSkyscraper]

end HilbertCubeDerivedProperBaseChangePublicAPITest
