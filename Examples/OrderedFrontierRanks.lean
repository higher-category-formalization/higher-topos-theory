module

import HigherToposTheory.Chapter7.OrderedFrontierRanks

open Set Topology HigherToposTheory.OrderedFrontierRank

variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]

/-- A boundary test that would fail with the intersection of the ambient frontier instead of
the frontier of the trace: on the singleton at the endpoint, the trace of the open ray is empty. -/
example [DenselyOrdered M] [NoMaxOrder M] (a : M) :
    Subtype.val '' frontier ((Subtype.val : ({a} : Set M) → M) ⁻¹' Ioi a) = ∅ ∧
      a ∈ frontier (Ioi a) := by
  have h : (Subtype.val : ({a} : Set M) → M) ⁻¹' Ioi a = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,hx⟩
    have hxa : x = a := Set.mem_singleton_iff.mp hx
    simp [hxa]
  rw [h, frontier_empty, image_empty, frontier_Ioi]
  exact ⟨rfl, mem_singleton a⟩

/-- With the diagonal as the chosen graph, the strict subgraph cuts a plane of rank three.
The assertion is about the actual relative frontier, not a rank supplied by the caller. -/
example [Infinite M] :
    let f : Unit → M → M := fun _ => id
    let g := arrangementCurve f
    let k := (Set.univ : Set (M × M))
    let w := {p : M × M | p.2 < p.1}
    planarRank g k = 3 ∧
      planarRank g (Subtype.val '' frontier ((Subtype.val : k → M × M) ⁻¹' w)) < 3 := by
  let f : Unit → M → M := fun _ => id
  let k := (Set.univ : Set (M × M))
  let w := {p : M × M | p.2 < p.1}
  have h : planarRank (arrangementCurve f) k = 3 := planarRank_univ f
  have trace (i j : Unit) : UnaryCells {x | f i x < f j x} := by
    simpa [f] using (UnaryCells.empty : UnaryCells (∅ : Set M))
  have hw : ArrangementCut f w := ArrangementCut.subgraph ()
  refine ⟨h, ?_⟩
  exact (arrangement_rank_strict_drop (fun _ => continuous_id) trace hw
    (by rw [h]; decide : planarRank (arrangementCurve f) k ≠ 0)).trans_le h.le
