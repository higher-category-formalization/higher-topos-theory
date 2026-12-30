module

import HigherToposTheory.Chapter7.DyadicGroupoidTower

/-!
Import and exposure check for `HigherToposTheory.Chapter7.DyadicGroupoidTower`.
-/

open CategoryTheory HigherToposTheory.DyadicTower

example : List Lean.Name := [
  ``Stage,
  ``val,
  ``arr,
  ``zeroStage,
  ``pref,
  ``bond,
  ``double,
  ``base,
  ``eval,
  ``stageEquivalence,
  ``original_one_object,
  ``base_bond_map,
  ``extend,
  ``pref_extend,
  ``val_eqToHom,
  ``lift_bond,
  ``lift_bond_target,
  ``Lim,
  ``LHom,
  ``atStage,
  ``atStage_naturality,
  ``coherentPoint,
  ``trivialPoint,
  ``alternatingPoint,
  ``finitePrefixCoord,
  ``finitePrefixCoord_bond,
  ``exists_finitePrefix_hom,
  ``iso_every_stage,
  ``not_hom,
  ``not_iso,
  ``base_square,
  ``tower_square,
  ``liftTower,
  ``liftTower_eval,
  ``coord_eqToHom,
  ``joint,
  ``existsUnique_lift,
  ``nerve_component_iff,
  ``stage_connected,
  ``ComponentsLimit,
  ``HigherToposTheory.DyadicTower.compare,
  ``comparison_not_injective,
  ``simplex_existsUnique,
  ``components_limit_singleton]

-- Verify `module` exposure of core definitions and groupoid structure.
example (n : ℕ) (x y : Stage n) : (x ⟶ y) = ℤ := rfl
example (n : ℕ) : (zeroStage n).twist = fun _ ↦ 0 := rfl
example : alternatingPoint.obj 2 = ⟨fun i ↦ ((i.val % 2 : ℕ) : ℤ)⟩ := rfl
example : finitePrefixCoord 1 1 = 1 := rfl
