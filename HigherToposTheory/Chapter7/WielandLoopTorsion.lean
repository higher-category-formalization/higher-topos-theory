module

public import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Torsion in families of based loops

In [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=755)
(April 2017, printed p. 737), the torsion hypothesis concerns the homotopy
groups of the coefficient space. A family of based loops parametrized by
a `j`-cube and constant on its boundary gives a loop in the space of
generalized `j`-loops. We transfer the torsion hypothesis to this group.
-/

public section

open scoped Topology

universe u

namespace HigherToposTheory.WielandProfiniteSite

variable {K : Type u} [TopologicalSpace K] {x : K} {j p : ℕ}

/-- Split off the very coordinate used by `HomotopyGroup.group`, so the
currying equivalence preserves multiplication by construction. Reindex
the remaining coordinates by `Fin j` via a pointed homeomorphism. -/
private noncomputable def loopGroupEquiv (j : ℕ) (x : K) :
    π_ (j + 1) K x ≃* FundamentalGroup (GenLoop (Fin j) K x) GenLoop.const := by
  let i := Classical.arbitrary (Fin (j + 1))
  let e := homotopyGroupEquivFundamentalGroup (x := x) i
  let h := GenLoop.congr x (finSuccAboveEquiv i).symm
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h.toHomotopyEquiv
  exact e.mulEquiv.trans (F.fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk GenLoop.const))

/-- If every class in `π_(j+1)(K,x)` is killed by a power of `p`, the same
holds for loops based at the constant `j`-loop. The exponent may depend
on the class, also in degree `j = 0`. -/
theorem fundamentalGroup_genLoop_pPowerTorsion
    (ht : ∀ γ : π_ (j + 1) K x, ∃ k : ℕ, γ ^ (p ^ k) = 1) :
    ∀ γ : FundamentalGroup (GenLoop (Fin j) K x) GenLoop.const,
      ∃ k : ℕ, γ ^ (p ^ k) = 1 := by
  intro γ
  obtain ⟨a, rfl⟩ := (loopGroupEquiv j x).surjective γ
  obtain ⟨k, hk⟩ := ht a
  exact ⟨k, by rw [← map_pow, hk, map_one]⟩

end HigherToposTheory.WielandProfiniteSite
