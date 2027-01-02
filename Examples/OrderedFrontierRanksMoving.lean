module

import HigherToposTheory.Chapter7.OrderedFrontierRanks

open Set Topology HigherToposTheory.OrderedFrontierRank

namespace HigherToposTheory.Examples.OrderedFrontierRanksMoving

section
variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]

-- Distinguish a vertical line, moving diagonal, and horizontal constant graph
-- by actual points in their ranges.
private def family (a : M) : Bool → M → M
  | false => id
  | true => fun _ ↦ a

omit [LinearOrder M] [OrderTopology M] in
private theorem continuous_family (a : M) (i : Bool) : Continuous (family a i) := by
  cases i
  · exact continuous_id
  · exact continuous_const

theorem vertical_closed_embedding (a : M) :
    IsClosedEmbedding (arrangementCurve (family a) (.inl a)) :=
  arrangementCurve_closed _ (continuous_family a) (.inl a)

theorem diagonal_closed_embedding (a : M) :
    IsClosedEmbedding (arrangementCurve (family a) (.inr false)) :=
  arrangementCurve_closed _ (continuous_family a) (.inr false)

theorem horizontal_closed_embedding (a : M) :
    IsClosedEmbedding (arrangementCurve (family a) (.inr true)) :=
  arrangementCurve_closed _ (continuous_family a) (.inr true)

omit [LinearOrder M] [TopologicalSpace M] [OrderTopology M] in
theorem actual_curve_ranges_distinct (a b : M) (hab : a ≠ b) :
    (a, b) ∈ range (arrangementCurve (family a) (.inl a)) ∧
    (a, b) ∉ range (arrangementCurve (family a) (.inr false)) ∧
    (b, a) ∈ range (arrangementCurve (family a) (.inr true)) ∧
    (b, a) ∉ range (arrangementCurve (family a) (.inl a)) := by
  refine ⟨⟨b, rfl⟩, ?_, ⟨b, rfl⟩, ?_⟩
  · rintro ⟨x, e⟩
    have hx : x = a := congrArg Prod.fst e
    have hy : x = b := congrArg Prod.snd e
    exact hab (hx.symm.trans hy)
  · rintro ⟨x, e⟩
    exact hab (congrArg Prod.fst e)

private def half (a : M) : Bool → Set M
  | false => Iic a
  | true => Ici a

private theorem halfClosed (a : M) (i : Bool) : IsClosed (half a i) := by
  cases i
  · exact isClosed_Iic
  · exact isClosed_Ici

omit [TopologicalSpace M] [OrderTopology M] in
private theorem halfCover (a x : M) : ∃ i, x ∈ half a i := by
  rcases le_total x a with h | h
  · exact ⟨false, h⟩
  · exact ⟨true, h⟩

-- The endpoint lies in the image of a *relative* frontier of a member
-- of the actual two-half closed covering, not an assumed ambient boundary.
theorem endpoint_in_relative_frontier_cover [DenselyOrdered M] [NoMaxOrder M] (a : M) :
    a ∈ ⋃ i : Bool, (Subtype.val : half a i → M) ''
      frontier ((Subtype.val : half a i → M) ⁻¹' Ioi a) := by
  refine frontier_subset_images_closed_cover
    (fun i : Bool ↦ (Subtype.val : half a i → M))
    (fun i ↦ (halfClosed a i).isClosedEmbedding_subtypeVal.isClosedMap)
    (fun _ ↦ continuous_subtype_val)
    (fun x ↦ by
      obtain ⟨i, hi⟩ := halfCover a x
      exact ⟨i, ⟨x, hi⟩, rfl⟩)
    (Ioi a) ?_
  simpa only [frontier_Ioi] using (mem_singleton a)

-- The other member has empty actual relative frontier for this cut.
omit [OrderTopology M] in
theorem lower_half_relative_frontier_empty (a : M) :
    (Subtype.val : half a false → M) ''
      frontier ((Subtype.val : half a false → M) ⁻¹' Ioi a) = ∅ := by
  have h : (Subtype.val : half a false → M) ⁻¹' Ioi a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (not_lt_of_ge x.property) hx
  rw [h, frontier_empty, image_empty]

-- Exercise the finite-preimage proof on the actual full diagonal,
-- not just a one-point subset. The ambient cut need not have finite frontier.
theorem actual_diagonal_frontier_finite (a : M) :
    (Subtype.val '' frontier
      ((Subtype.val : range (fun x : M ↦ (x, x)) → M × M) ⁻¹' {p | a < p.1})).Finite := by
  apply finite_frontier_trace_on_embedded_line (isEmbedding_graph continuous_id)
  · exact subset_rfl
  · change UnaryCells (Ioi a)
    exact UnaryCells.Ioi a

end

end HigherToposTheory.Examples.OrderedFrontierRanksMoving
