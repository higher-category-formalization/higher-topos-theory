module

import HigherToposTheory.Chapter7.WielandSieveFactorizationLimits

/-! A cone given on the orbit site can be tested over eligible arrows by observing
only its projection from the total category of factorizations. -/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.SieveFactorization HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p}

local notation "I" => orbitInclusion p

set_option backward.isDefEq.respectTransparency false in
example (R : Sieve X)
    (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op) ⟶ spaces.{0})
    (h : IsLimitDiagram (liftedConeMap (totalProj I R) ≫ c)) :
    IsLimitDiagram (liftedConeMap (ObjectProperty.ι (fun a : CostructuredArrow I X ↦ R a.hom) ⋙
      CostructuredArrow.proj I X) ≫ c) := by
  let q := CostructuredArrow.proj I X
  rw [liftedConeMap_comp_assoc]
  apply (orbitProbeCone_limit_iff_total R (liftedConeMap q ≫ c)).2
  rw [← liftedConeMap_comp_assoc, ← liftedConeMap_comp_assoc]
  exact h
