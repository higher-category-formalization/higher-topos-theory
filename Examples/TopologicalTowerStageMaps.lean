module

import HigherToposTheory.Chapter7.TopologicalTowerProducts
import Mathlib.Topology.Instances.Nat

open CategoryTheory Limits Set Topology
open HigherToposTheory.TopologicalTowerProducts

namespace HigherToposTheory.Examples.TopologicalTowerStageMaps

noncomputable section

-- The existing actual Example checks the nonconstant discrete Nat tower
-- after multiplication by the interval and by a topological simplex.
-- This additional witness tests the essential union condition: a tower
-- made only of its zero vertex cannot have the whole Nat space as colimit.
private abbrev missingTower (_ : ℕ) : Set ℕ := {k | k = 0}
private theorem missing_monotone : Monotone missingTower :=
  fun _ _ _ _ hx ↦ hx

example : ¬ Nonempty (IsColimit (subsetTowerCocone missingTower missing_monotone)) := by
  intro h
  have hcover := ((subsetTowerCocone_isColimit_iff missingTower missing_monotone).1 h).1
  have hm : (1 : ℕ) ∈ ⋃ n, missingTower n := hcover.symm ▸ mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.1 hm
  change (1 : ℕ) = 0 at hn
  exact Nat.one_ne_zero hn

-- A genuinely increasing tower: a vertex missing from stage one appears
-- later, and its actual transition to a larger stage preserves its value.
private abbrev stage (n : ℕ) : Set ℕ := {k | k ≤ n}
private theorem stage_monotone : Monotone stage :=
  fun _ _ h _ hx ↦ hx.trans h

example : (2 : ℕ) ∉ stage 1 := by decide
example : (2 : ℕ) ∈ stage 2 := by decide
example :
    ((subsetTower stage stage_monotone).map (homOfLE (by decide : (2 : ℕ) ≤ 4)))
      (⟨2, by decide⟩ : stage 2) = (⟨2, by decide⟩ : stage 4) := rfl
example :
    (subsetTowerCocone stage stage_monotone).ι.app 4 (⟨2, by decide⟩ : stage 4) = (2 : ℕ) :=
  subsetTowerCocone_ι_apply _ _ _ _


end
end HigherToposTheory.Examples.TopologicalTowerStageMaps
