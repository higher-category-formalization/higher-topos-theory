module

import HigherToposTheory.Chapter7.DiscreteGroupContinuousCohomology
import Mathlib.Data.ZMod.Basic

/-! Continuous and ordinary cohomology for a genuine finite cyclic group. -/

open CategoryTheory TopRep ContRepresentation
  HigherToposTheory.DiscreteGroupContinuousCohomology

namespace HigherToposTheory.Examples.DiscreteGroupContinuousCohomology

local notation "G" => Multiplicative (ZMod 2)

local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

/-- The trivial continuous integral representation of the cyclic group of order two. -/
abbrev trivialCyclicRep : TopRep ℤ G := TopRep.of (ContRepresentation.trivial ℤ G ℤ)

/-- The actual continuous and ordinary cohomology modules are isomorphic in every degree. -/
example (n : ℕ) :
    Nonempty ((forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).obj
      (continuousCohomology n trivialCyclicRep) ≅ groupCohomology (ordinaryRep trivialCyclicRep) n) :=
  ⟨continuousOrdinaryCohomologyIso trivialCyclicRep n⟩

/-- A nonconstant function on the genuine two-element cyclic group gives an actual
homogeneous cochain whose inhomogeneous value at the generator is one. -/
example :
    let F : (Fin 1 → G) → trivialCyclicRep := fun x ↦ (x 0).toAdd.val
    let σ := (inhomogeneousCochainEquiv trivialCyclicRep 1).symm F
    inhomogeneousCochainEquiv trivialCyclicRep 1 σ ![Multiplicative.ofAdd (1 : ZMod 2)] = 1 := by
  simp only [LinearEquiv.apply_symm_apply]
  decide

end HigherToposTheory.Examples.DiscreteGroupContinuousCohomology
