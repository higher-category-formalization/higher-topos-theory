module

public import HigherToposTheory.Chapter7.WielandSuspendedAdditive
public import Mathlib.Data.Fintype.Powerset

/-!
# Mixed tests on the product of two degree-one coordinates

For HTT Warning 7.2.2.31 a mixed test sums evaluations over all placements
of the first colour. Requiring this sum to descend to pointed classes
keeps the cycle condition explicit.
-/

@[expose] public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "z" => zeroVertex (ZMod 2) 1
local notation "P" => (EM 1 ⊗ EM 1)

/-- A mixed family of simplices with a well-defined sum on pointed classes. -/
structure MixedTest (k p : ℕ) where
  left : {s : Finset (Fin k) // s.card = p} → (EM 1) _⦋k⦌
  right : {s : Finset (Fin k) // s.card = p} → (EM 1) _⦋k⦌
  left_edge : ∀ s i, (left s).1.1 (SimplexCategory.mkOfSucc i) = if i ∈ s.val then 1 else 0
  right_edge : ∀ s i, (right s).1.1 (SimplexCategory.mkOfSucc i) = if i ∈ s.val then 0 else 1
  read : PointH (show P _⦋0⦌ from (z, z)) k →ₗ[ZMod 2] ZMod 2
  evaluate : ∀ (f : P ⟶ EM k) (hf : f.app _ (z, z) = zeroVertex (ZMod 2) k),
    read (pointRep (show P _⦋0⦌ from (z, z)) f hf) =
      ∑ s : {s : Finset (Fin k) // s.card = p}, (f.app _ (left s, right s)).1.1 (𝟙 _)

end HigherToposTheory.WielandTower
