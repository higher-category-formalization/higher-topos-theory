module

public import HigherToposTheory.Chapter7.WielandTwoTestPull

/-!
# External cup products on pointed representatives

For the unshifted comparison studied in connection with HTT Warning 7.2.2.31,
we express the symmetry from `SumTest.external` on cocycles in any two degrees.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridTest

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Under the kernel condition, swapping the projections preserves the pointed
class of the external cup product. -/
theorem external_rep {X : SSet.{0}} {x : X _⦋0⦌}
    (E : SeedKernel.Evaluated x) (hk : E.R.Kernel) {p q : ℕ}
    (f : X ⟶ EM p) (g : X ⟶ EM q)
    (hf : f.app _ x = zeroVertex (ZMod 2) p) (hg : g.app _ x = zeroVertex (ZMod 2) q) :
    let w : (X ⊗ X) _⦋0⦌ := (x, x)
    pointRep w (cupKCocycles (fst X X ≫ f) (snd X X ≫ g))
        (cup_point w (fst X X ≫ f) (snd X X ≫ g) hf hg) =
      pointRep w (cupKCocycles (snd X X ≫ f) (fst X X ≫ g))
        (cup_point w (snd X X ≫ f) (fst X X ≫ g) hf hg) := by
  have h := SumTest.external E hk (pointRep x f hf) (pointRep x g hg)
  rw [TwoTest.pull_left f hf, TwoTest.pull_right g hg,
    TwoTest.pull_right f hf, TwoTest.pull_left g hg] at h
  intro w
  rw [← SeedCup.product_rep w (fst X X ≫ f) (snd X X ≫ g) hf hg,
    ← SeedCup.product_rep w (snd X X ≫ f) (fst X X ≫ g) hf hg]
  exact h

end HigherToposTheory.WielandTower.GridTest
