module

import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.SmallestNeighborhoodsHypercomplete

/-!
# The infinite pseudosphere

Let `X` be the infinite pseudosphere: it has two points of each level, and every point is smaller
than all points of smaller levels. The open subsets are the lower sets.

1. `X` satisfies the conditions on a coherent space, and it is irreducible without a generic point.
   So it is not sober.
2. The smallest neighbourhoods of the points form a basis of `X`. By
   `hypercompletion_eq_top_of_smallest_nhds` the ∞-topos `Shv(X)` would be hypercomplete if this
   basis were closed under binary intersections. The smallest neighbourhoods of the two points of
   level `0` intersect in the set of all points of levels `≥ 1`, which is not the smallest
   neighbourhood of a point. Since `Shv(X)` is not hypercomplete, the condition on intersections
   cannot be omitted.
-/

open HigherToposTheory HigherToposTheory.PseudoSphere TopologicalSpace

namespace HigherToposTheory.Examples.NonHypercompleteNoetherianSpace

example : CompactSpace PseudoSphere ∧ PrespectralSpace PseudoSphere ∧
    QuasiSeparatedSpace PseudoSphere := ⟨inferInstance, inferInstance, inferInstance⟩

/-- Two nonempty open subsets of `X` have a common point. -/
theorem isIrreducible_univ : IsIrreducible (Set.univ : Set PseudoSphere) := by
  refine ⟨Set.univ_nonempty, fun U V hU hV ⟨x, _, hx⟩ ⟨y, _, hy⟩ ↦
    ⟨⟨max x.level y.level + 1, true⟩, trivial, hU (.inr ?_) hx, hV (.inr ?_) hy⟩⟩
  · exact Nat.lt_succ_of_le (le_max_left _ _)
  · exact Nat.lt_succ_of_le (le_max_right _ _)

example : ¬ QuasiSober PseudoSphere := fun h ↦ by
  obtain ⟨x, hx⟩ := h.sober isIrreducible_univ isClosed_univ
  have h' : (⟨x.level + 1, true⟩ : PseudoSphere) ∈ closure {x} := hx.symm ▸ trivial
  rw [Topology.IsLowerSet.closure_singleton] at h'
  exact absurd (level_le_of_le h') (by simp)

/-- The smallest neighbourhoods of the points of `X`. -/
def B : Set (Opens PseudoSphere) := Set.range fun x ↦ ⟨Set.Iic x, IsLowerSet.Iic x⟩

theorem isBasis_B : Opens.IsBasis B :=
  Opens.isBasis_iff_nbhd.2 fun {_} x hx ↦ ⟨_, ⟨x, rfl⟩, le_refl x, (isLeast_nhds x).2 hx⟩

theorem exists_smallest : ∀ U ∈ B, ∃ y ∈ U, ∀ V : Opens PseudoSphere, y ∈ V → U ≤ V := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x, le_refl x, fun _ h ↦ (isLeast_nhds x).2 h⟩

/-- The basis `B` satisfies all conditions of `hypercompletion_eq_top_of_smallest_nhds` except the
one on intersections, and the conclusion does not hold for `X`. -/
example : ¬ ∀ (X : Type) [TopologicalSpace X] (B : Set (Opens X)), Opens.IsBasis B →
    (∀ U ∈ B, ∃ y ∈ U, ∀ V : Opens X, y ∈ V → U ≤ V) →
      hypercompletion (sheavesOfSpace (ULift.{1} X) spaces.{0} : SSet.{1}) = ⊤ := fun h ↦ by
  have e : PseudoSphere ≃ₜ ULift.{0} PseudoSphere := Homeomorph.ulift.symm
  let φ := e.opensCongr
  refine hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0} (h _ (φ '' B) ?_ ?_)
  · refine Opens.isBasis_iff_nbhd.2 fun {U} x hx ↦ ?_
    obtain ⟨U, rfl⟩ := φ.surjective U
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.1 isBasis_B (U := U) (x := e.symm x) hx
    exact ⟨_, ⟨V, hV, rfl⟩, hxV, φ.monotone hVU⟩
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨y, hy, hU⟩ := exists_smallest U hU
    refine ⟨e y, ?_, fun V hV ↦ ?_⟩
    · change e.symm (e y) ∈ U
      rwa [e.symm_apply_apply]
    · obtain ⟨V, rfl⟩ := φ.surjective V
      refine φ.monotone (hU V ?_)
      change e.symm (e y) ∈ V at hV
      rwa [e.symm_apply_apply] at hV

/-- The smallest neighbourhoods of the two points of level `0` belong to `B`, but their intersection
does not. -/
example : ¬ ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B := fun h ↦ by
  obtain ⟨x, hx⟩ := h _ ⟨⟨0, true⟩, rfl⟩ _ ⟨⟨0, false⟩, rfl⟩
  have key (y : PseudoSphere) : y ≤ x ↔ y ≤ ⟨0, true⟩ ∧ y ≤ ⟨0, false⟩ :=
    Set.ext_iff.1 (congrArg (fun U : Opens PseudoSphere ↦ (U : Set PseudoSphere)) hx) y
  have hx₀ : 0 < x.level := by
    obtain ⟨h₁, h₂⟩ := (key x).1 le_rfl
    rcases h₁ with rfl | h₁
    · rcases h₂ with h₂ | h₂
      · exact absurd (congrArg side h₂) (by decide)
      · exact h₂
    · exact h₁
  have h₁ := (key ⟨x.level, !x.side⟩).2 ⟨.inr hx₀, .inr hx₀⟩
  rcases h₁ with h₁ | h₁
  · exact Bool.not_ne_self _ (congrArg side h₁)
  · exact lt_irrefl _ h₁

end HigherToposTheory.Examples.NonHypercompleteNoetherianSpace
