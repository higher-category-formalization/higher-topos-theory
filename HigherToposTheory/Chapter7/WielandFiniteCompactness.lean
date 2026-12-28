module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Finset.Defs
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness for finite-valued assignments

In the Wieland extension problem, a coordinate specifies the image of one homogeneous
element. Each linearity, square or restriction equation uses only finitely many coordinates.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Finitely supported constraints on a product of finite types have a simultaneous
solution if every finite subsystem does. The finite solutions need not be compatible. -/
theorem finite_constraints {I C : Type} {V : I → Type} [∀ i, Finite (V i)]
    (R : C → (∀ i, V i) → Prop)
    (locality : ∀ c, ∃ s : Finset I, ∀ x y : ∀ i, V i, (∀ i ∈ s, x i = y i) → R c x → R c y)
    (sat : ∀ t : Finset C, ∃ x, ∀ c ∈ t, R c x) : ∃ x, ∀ c, R c x := by
  let top (i : I) : TopologicalSpace (V i) := ⊥
  have discr (i : I) : DiscreteTopology (V i) := discreteTopology_bot _
  let A (c : C) := {x | R c x}
  suffices (⋂ c, A c).Nonempty by simpa [Set.Nonempty, A] using this
  apply CompactSpace.iInter_nonempty
  · intro c
    obtain ⟨s, hs⟩ := locality c
    -- Each solution set is pulled back from a finite discrete product.
    have h : s.restrict ⁻¹' (s.restrict '' A c) = A c := by
      refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
      rintro y ⟨x, hx, hxy⟩
      exact hs x y (fun i hi => congrFun hxy ⟨i, hi⟩) hx
    rw [← h]
    exact (isClosed_discrete _).preimage s.continuous_restrict
  · intro t
    simpa [Set.Nonempty, A] using sat t

end HigherToposTheory.WielandUnstableSquares
