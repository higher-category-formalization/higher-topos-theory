module

import HigherToposTheory.Chapter7.DiscreteCohomologyNaturality
import Mathlib.Data.ZMod.Basic

/-! Naturality for the actual nonidentity quotient of cyclic groups of orders four and two. -/

open CategoryTheory TopRep ContRepresentation
open HigherToposTheory.DiscreteGroupContinuousCohomology

namespace HigherToposTheory.Examples.DiscreteCohomologyNaturality

local notation "G₂" => Multiplicative (ZMod 2)
local notation "G₄" => Multiplicative (ZMod 4)

local instance : TopologicalSpace G₂ := ⊥
local instance : TopologicalSpace G₄ := ⊥
local instance : DiscreteTopology G₂ := ⟨rfl⟩
local instance : DiscreteTopology G₄ := ⟨rfl⟩

/-- The actual finite cyclic group reduction modulo two. -/
def quotientMap : G₄ →ₜ* G₂ where
  toMonoidHom := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toMultiplicative
  continuous_toFun := continuous_of_discreteTopology

/-- The quotient identifies two distinct elements. -/
example : ¬ Function.Injective quotientMap := by
  intro h
  have he : quotientMap (Multiplicative.ofAdd (2 : ZMod 4)) =
      quotientMap (Multiplicative.ofAdd (0 : ZMod 4)) := by decide
  exact (by decide : (2 : ZMod 4) ≠ 0) (h he)

/-- The actual trivial continuous representations of the cyclic groups. -/
abbrev cyclicTrivialRep (m : ℕ) : TopRep ℤ (Multiplicative (ZMod m)) :=
  TopRep.of (ContRepresentation.trivial ℤ (Multiplicative (ZMod m)) ℤ)

/-- A nonidentity coefficient morphism, multiplication by two. -/
def coefficientMap : TopRep.res quotientMap (cyclicTrivialRep 2) ⟶ cyclicTrivialRep 4 :=
  TopRep.ofHom {
    toContinuousLinearMap := (2 : ℤ) • ContinuousLinearMap.id ℤ ℤ
    isIntertwining' g := by rfl }

/-- Naturality for this actual group reduction and coefficient morphism in every degree. -/
example (n : ℕ) :
    (forget₂ (TopModuleCat ℤ) (ModuleCat ℤ)).map (ContinuousCohomology.map quotientMap coefficientMap n) ≫
        (continuousOrdinaryCohomologyIso (cyclicTrivialRep 4) n).hom =
      (continuousOrdinaryCohomologyIso (cyclicTrivialRep 2) n).hom ≫
        groupCohomology.map (quotientMap : G₄ →* G₂) (ordinaryIntertwiner quotientMap coefficientMap) n :=
  continuousOrdinaryCohomologyIso_natural quotientMap coefficientMap n

end HigherToposTheory.Examples.DiscreteCohomologyNaturality
