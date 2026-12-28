module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Factoring a mod-two functional through boundary evaluations

For cycle detection in HTT Warning 7.2.2.31, a functional vanishing on cycles
descends to the range of the boundary map and extends to the ambient space.
Neither space needs to be finite-dimensional.
-/

namespace HigherToposTheory.WielandTower.FreeCycle

/-- A functional killing the kernel of a linear map factors through that map. -/
public theorem factor {U V : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V]
    (A : U →ₗ[ZMod 2] V) (B : U →ₗ[ZMod 2] ZMod 2)
    (h : LinearMap.ker A ≤ LinearMap.ker B) :
    ∃ L : V →ₗ[ZMod 2] ZMod 2, ∀ u, L (A u) = B u := by
  have hk : A.rangeRestrict.ker ≤ B.ker := by simpa using h
  obtain ⟨L, hL⟩ := (LinearMap.liftOfSurjective A.surjective_rangeRestrict ⟨B, hk⟩).exists_extend
  exact ⟨L, fun u => (LinearMap.congr_fun hL (A.rangeRestrict u)).trans
    (LinearMap.equivOfSurjective_apply A.surjective_rangeRestrict hk)⟩

end HigherToposTheory.WielandTower.FreeCycle
