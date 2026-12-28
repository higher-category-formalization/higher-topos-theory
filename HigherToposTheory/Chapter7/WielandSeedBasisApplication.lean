module

public import HigherToposTheory.Chapter7.WielandSeedBasisTest
public import HigherToposTheory.Chapter7.WielandSeedCupApplication

/-!
# A spanning-family test for the initial comparison

For HTT Warning 7.2.2.31, the top square handles each repeated input.
Under the stated generation hypothesis, the remaining initial comparison
test uses only distinct pairs in the selected homogeneous spanning family.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open SeedKernel JointTower StartTower SeedCup

variable {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)
  (S : ∀ k, Set (PointH z k)) (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)

include hs in
/-- It suffices to check mixed products on one splitting and one spanning family. -/
theorem kernel_iff_mixed (hg : ∀ k a, Hull (Free E) k a) :
    E.R.Kernel ↔ ∃ D : Split E, Mixed D S := by
  rw [kernel_iff_exists_multiplicative E hg]
  exact exists_congr fun D => multiplicative_iff_mixed D S hs

include hs in
/-- The comparison supplied by the mixed tests keeps the seed and its base map. -/
theorem initial_of_mixed (hg : ∀ k a, Hull (Free E) k a) (D : Split E) (hm : Mixed D S) :
    ∃ U : Compared (input z 0) 0 z 0, U.A = E.R.stage ∧ HEq U.base E.R.j :=
  exists_initial E hg ⟨D, (multiplicative_iff_mixed D S hs).mpr hm⟩

end HigherToposTheory.WielandTower.SeedBasis
