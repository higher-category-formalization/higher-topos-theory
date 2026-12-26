module

import HigherToposTheory

open HigherToposTheory HigherToposTheory.WielandProfiniteSite

example : List Lean.Name :=
  [``projectionTowerOp,
    ``projectionTowerOp_map,
    ``TowerIndex,
    ``spaceStalkTower,
    ``spaceStalkTower_projection,
    ``spaceStalk,
    ``spaceStalk_colimitTransformation,
    ``isLeftExact_spaceStalk,
    ``orbitStage,
    ``orbitRefinement,
    ``orbitStage_nat,
    ``orbitStage_surjective,
    ``exists_component_lift_spaceStalk,
    ``isEffectiveEpimorphism_of_isIso_spaceStalk,
    ``reflectsIsoOnMonomorphisms_spaceStalk,
    ``isInfinityConnective_of_isIso_spaceStalk]
