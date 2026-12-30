module

public import HigherToposTheory.Chapter7.CoveringDimension
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.InductiveDimension.Classes

import HigherToposTheory.Chapter7.CoveringDimensionUnions
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Covering dimension of subsets of Euclidean space

Let `E` be a real vector space of finite dimension `n`, with its Hausdorff vector space topology.
Every subspace of `E` has covering dimension at most `n` (`hasCoveringDimLE_of_isEmbedding`,
`hasCoveringDimLE_finrank`). The subspace need not be closed or locally compact.

We may take `E = ℝⁿ`. Let `A` be a subset of `ℝⁿ`, and let `A k` be the set of points of `A` with
exactly `k` rational coordinates, for `k = 0, …, n`. By `hasCoveringDimLE_iUnion_fin` it suffices to
show that each `A k` has covering dimension at most `0`. By the countable sum theorem
(`HasCoveringDimLE.of_countable_isClosed`) this can be checked on the closed subsets of `A k` where
the coordinates in a set `I` of `k` indices have given rational values. On such a subset the
coordinates in `I` are constant and the other ones are irrational. So the preimages of boxes with
rational end points in the other coordinates form a basis of clopen subsets
(`zeroDimensionalSpace_of_forall_irrational`), and a second countable space with such a basis has
covering dimension at most `0` (`hasCoveringDimLE_zero_of_zeroDimensionalSpace`).

We do not show that `ℝⁿ` has covering dimension exactly `n`. For `n = 1` see `coveringDim_real`.
-/

public section

open Set TopologicalSpace Topology

universe u v

namespace HigherToposTheory

/-- Suppose that the topology of `Y` is induced by a map to `ℝ^ι`, where `ι` is finite, such that
each coordinate is constant or takes only irrational values. Then `Y` has a basis of clopen
subsets. -/
theorem zeroDimensionalSpace_of_forall_irrational {Y : Type u} [TopologicalSpace Y] {ι : Type v}
    [Finite ι] {e : Y → ι → ℝ} (he : IsInducing e)
    (hY : ∀ i, (∃ c, ∀ y, e y i = c) ∨ ∀ y, Irrational (e y i)) : ZeroDimensionalSpace Y := by
  have := Fintype.ofFinite ι
  refine zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.2
    (isTopologicalBasis_of_isOpen_of_nhds (fun _ hU ↦ hU.isOpen) fun y U hy hU ↦ ?_)
  obtain ⟨ε, hε, hεU⟩ := (he.basis_nhds Metric.nhds_basis_ball).mem_iff.1 (hU.mem_nhds hy)
  have hc (i : ι) : Continuous fun z ↦ e z i := (continuous_apply i).comp he.continuous
  have key (i : ι) : ∃ C : Set Y, IsClopen C ∧ y ∈ C ∧ ∀ z ∈ C, dist (e z i) (e y i) < ε := by
    rcases hY i with ⟨c, h⟩ | h
    · exact ⟨univ, isClopen_univ, trivial, fun z _ ↦ by rwa [h z, h y, dist_self]⟩
    · obtain ⟨a, ha, hay⟩ := exists_rat_btwn (sub_lt_self (e y i) hε)
      obtain ⟨b, hyb, hb⟩ := exists_rat_btwn (lt_add_of_pos_right (e y i) hε)
      refine ⟨(fun z ↦ e z i) ⁻¹' Ioo a b, ⟨?_, isOpen_Ioo.preimage (hc i)⟩, ⟨hay, hyb⟩,
        fun z hz ↦ abs_sub_lt_iff.2 ⟨by linarith [hz.2], by linarith [hz.1]⟩⟩
      have hab : (fun z ↦ e z i) ⁻¹' Ioo (a : ℝ) b = (fun z ↦ e z i) ⁻¹' Icc (a : ℝ) b := by
        ext z
        exact ⟨fun hz ↦ ⟨hz.1.le, hz.2.le⟩, fun hz ↦
          ⟨hz.1.lt_of_ne ((h z).ne_rat a).symm, hz.2.lt_of_ne ((h z).ne_rat b)⟩⟩
      rw [hab]
      exact isClosed_Icc.preimage (hc i)
  choose C hC hyC hCε using key
  exact ⟨⋂ i, C i, isClopen_iInter_of_finite hC, mem_iInter.2 hyC, fun z hz ↦
    hεU ((dist_pi_lt_iff hε).2 fun i ↦ hCε i z (mem_iInter.1 hz i))⟩

private theorem hasCoveringDimLE_subset_pi {n : ℕ} (A : Set (Fin n → ℝ)) :
    HasCoveringDimLE A n := by
  classical
  let Q (x : Fin n → ℝ) : Finset (Fin n) := {i | ¬ Irrational (x i)}
  have hA : A = ⋃ k : Fin (n + 1), {x ∈ A | (Q x).card = k} := by
    ext x
    refine ⟨fun hx ↦ mem_iUnion.2 ⟨⟨(Q x).card, Nat.lt_succ_of_le ?_⟩, hx, rfl⟩, fun hx ↦ ?_⟩
    · simpa using Finset.card_le_univ (Q x)
    · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact hk.1
  rw [hA]
  refine hasCoveringDimLE_iUnion_fin fun k ↦ ?_
  -- The points with exactly `k` rational coordinates.
  let S : Set (Fin n → ℝ) := {x ∈ A | (Q x).card = k}
  let K (p : {I : Finset (Fin n) // I.card = k} × (Fin n → ℚ)) : Set S :=
    {x | ∀ i ∈ p.1.1, x.1 i = p.2 i}
  refine HasCoveringDimLE.of_countable_isClosed (X := S) (K := K) (fun p ↦ ?_)
    (eq_univ_of_forall fun x ↦ ?_) fun p ↦ ?_
  · simp only [K, ofPred_forall]
    exact isClosed_biInter fun i _ ↦
      isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const
  · have h (i : Fin n) : ∃ q : ℚ, i ∈ Q x.1 → x.1 i = q := by
      by_cases hi : i ∈ Q x.1
      · obtain ⟨q, hq⟩ := not_not.1 (Finset.mem_filter.1 hi).2
        exact ⟨q, fun _ ↦ hq.symm⟩
      · exact ⟨0, fun h ↦ (hi h).elim⟩
    choose q hq using h
    exact mem_iUnion.2 ⟨⟨⟨Q x.1, x.2.2⟩, q⟩, hq⟩
  · have : ZeroDimensionalSpace (K p) := by
      refine zeroDimensionalSpace_of_forall_irrational (e := fun x ↦ x.1.1)
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal) fun i ↦ ?_
      by_cases hi : i ∈ p.1.1
      · exact Or.inl ⟨p.2 i, fun x ↦ x.2 i hi⟩
      · refine Or.inr fun x ↦ ?_
        have hsub : p.1.1 ⊆ Q x.1.1 := fun j hj ↦
          Finset.mem_filter.2 ⟨Finset.mem_univ j, not_not.2 ⟨p.2 j, (x.2 j hj).symm⟩⟩
        have hQ := Finset.eq_of_subset_of_card_le hsub (x.1.2.2.trans p.1.2.symm).le
        by_contra h
        exact hi (hQ ▸ Finset.mem_filter.2 ⟨Finset.mem_univ i, h⟩)
    exact hasCoveringDimLE_zero_of_zeroDimensionalSpace _

section VectorSpace

variable {E : Type v} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- **Subspaces of finite dimensional vector spaces.** Every space which embeds into a real vector
space of dimension `n` has covering dimension at most `n`. -/
theorem hasCoveringDimLE_of_isEmbedding {Y : Type u} [TopologicalSpace Y] {e : Y → E}
    (he : IsEmbedding e) : HasCoveringDimLE Y (Module.finrank ℝ E) := by
  let φ : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) := (Module.finBasis ℝ E).equivFunL
  have h := φ.toHomeomorph.isEmbedding.comp he
  exact (hasCoveringDimLE_subset_pi (range _)).of_homeomorph h.toHomeomorph.symm

variable (E) in
/-- A real vector space of dimension `n` has covering dimension at most `n`. -/
theorem hasCoveringDimLE_finrank : HasCoveringDimLE E (Module.finrank ℝ E) :=
  hasCoveringDimLE_of_isEmbedding .id

end VectorSpace

end HigherToposTheory
