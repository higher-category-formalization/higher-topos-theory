module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.CoherentSpaceSheaves
public import HigherToposTheory.Chapter7.FrameSheafTopos

import Mathlib.Topology.Sets.Opens

/-!
# The ∞-topos of sheaves of spaces on a topological space

For a small topological space `X` the ∞-category `sheavesOfSpace X spaces` is an ∞-topos
(`isInfinityTopos_sheavesOfSpace`). It is the ∞-topos of sheaves on the frame of open subsets of
`X`, see `Chapter7/FrameSheafTopos.lean`. There are no conditions on `X`.

The hypothesis `Small.{u} X` for a space in `Type (u + 1)` is the size convention of the library for
sheaves of spaces. It holds for `ULift.{u + 1} Y` with `Y` in `Type u`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The sheaves on a topological space are the sheaves on the complete lattice of its open
subsets. -/
theorem sheafObjects_eq_latticeSheafObjects (X : Type u) [TopologicalSpace X] (C : SSet.{u}) :
    sheafObjects X C = latticeSheafObjects (Opens X) C := by
  ext x
  constructor
  · intro h S
    refine h (sSup (S : Set (Opens X))) S ⟨S.lower, fun V hV ↦ le_sSup hV, ?_⟩
    rw [Opens.coe_sSup]
  · rintro h U S ⟨hS, hle, hU⟩
    obtain rfl : U = sSup S := by
      refine le_antisymm ?_ (sSup_le hle)
      rw [← SetLike.coe_subset_coe, Opens.coe_sSup]
      exact hU
    exact h ⟨S, hS⟩

/-- **Sheaves of spaces on a topological space form an ∞-topos.** This is the case of a topological
space in HTT Proposition 6.2.2.7, for the model `sheavesOfSpace X spaces` of the ∞-category of
sheaves. No condition on `X` is needed apart from the smallness. -/
theorem isInfinityTopos_sheavesOfSpace (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X] :
    IsInfinityTopos.{u, u + 1} (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  rw [sheavesOfSpace, sheafObjects_eq_latticeSheafObjects]
  exact isInfinityTopos_latticeSheafObjects (Opens X)

end HigherToposTheory
