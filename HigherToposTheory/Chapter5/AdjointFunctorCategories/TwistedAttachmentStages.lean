module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentCells
public import HigherToposTheory.Chapter3.MarkedPrismFiltration
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

namespace Lower

variable {n : ℕ}

/-- Rank in the actual attachment order. The interval coordinates decrease
and the lower dimension increases. -/
def rank (s : Lower n) : (Fin (n + 1))ᵒᵈ ×ₗ ((Fin (n + 1))ᵒᵈ ×ₗ ℕ) :=
  toLex (OrderDual.toDual s.offRow.rightMin,
    toLex (OrderDual.toDual s.offRow.stepRight, s.dim))

theorem rank_lt {s t : Lower n} (hne : s ≠ t) (h : s.val ⊂ t.upper) :
    s.rank < t.rank := by
  rw [rank, rank, Prod.Lex.toLex_lt_toLex, Prod.Lex.toLex_lt_toLex]
  exact rank_decreases hne h

theorem lower_ne_upper (s t : Lower n) : s.val ≠ t.upper := by
  intro h
  let a : {z : Finset (Vertex n) // OffRow z} := ⟨s.val, s.offRow⟩
  let b : {z : Finset (Vertex n) // OffRow z} := ⟨t.upper, t.upper_offRow⟩
  have he : a = b := Subtype.ext h
  have hp : s.offRow.pivot = t.upper_offRow.pivot :=
    congrArg (fun z : {a : Finset (Vertex n) // OffRow a} ↦ z.property.pivot) he
  change s.offRow.pivot = t.offRow.insert_pivot.pivot at hp
  rw [t.offRow.pivot_insert] at hp
  have hv : s.offRow.pivot ∈ t.upper := by
    rw [hp]
    exact Finset.mem_insert_self _ _
  exact s.pivot_notMem ((congrArg (fun z : Finset (Vertex n) ↦ s.offRow.pivot ∈ z) h).mpr hv)

theorem exists_pair {s : Finset (Vertex n)} (h : OffRow s) :
    ∃ p : Lower n, p.val ⊆ s ∧ s ⊆ p.upper := by
  by_cases hp : h.pivot ∈ s
  · let p : Lower n := ⟨s.erase h.pivot, ⟨h.erase_pivot, by
      rw [h.pivot_erase]; exact Finset.notMem_erase _ _⟩⟩
    have he : p.upper = s := by
      change insert h.erase_pivot.pivot (s.erase h.pivot) = s
      rw [h.pivot_erase, Finset.insert_erase hp]
    exact ⟨p, Finset.erase_subset _ _, he.ge⟩
  · exact ⟨⟨s, ⟨h, hp⟩⟩, le_rfl, Finset.subset_insert _ _⟩

noncomputable def region (S : Set (Lower n)) : (T (Δ[n] : SSet.{u})).Subcomplex :=
  twistedBoundary ⊔ ⨆ p : S, Subcomplex.range p.val.cell

/-- The earlier region is the original twisted boundary and the actual
ranges of all preceding upper simplices. -/
noncomputable def stage (s : Lower n) : (T (Δ[n] : SSet.{u})).Subcomplex :=
  region {p | p.rank < s.rank}

theorem mem_region_iff {d : ℕ} (S : Set (Lower n)) (x : (T (Δ[n] : SSet.{u})) _⦋d⦌) :
    x ∈ (region S).obj (op ⦋d⦌) ↔
      (∃ v, v ∉ intervalChainSupport (chain x)) ∨ ∃ p ∈ S, chain x ⊆ p.upper := by
  simp only [region, Subfunctor.max_obj, Set.mem_union, mem_twistedBoundary_iff,
    Subfunctor.iSup_obj, Set.mem_iUnion, mem_range_cell, Subtype.exists, exists_prop]

private theorem map_chain_subset {d : ℕ} (s : Lower n) (x : (Δ[s.dim] : SSet.{u}) _⦋d⦌) :
    chain (s.cell.app (op ⦋d⦌) x) ⊆ s.upper := by
  intro v hv
  obtain ⟨i, hi⟩ := (mem_chain _ _).mp hv
  rw [label_cell_app] at hi
  exact hi ▸ s.upperLabel_mem _

private theorem mem_image_chain_iff {d : ℕ} (s : Lower n) (x : (Δ[s.dim] : SSet.{u}) _⦋d⦌)
    (i : Fin (s.dim + 1)) :
    s.upperLabel i ∈ chain (s.cell.app (op ⦋d⦌) x) ↔ i ∈ Set.range (stdSimplex.objEquiv x).toOrderHom := by
  rw [mem_chain]
  exact exists_congr (fun j ↦ by rw [label_cell_app]; exact s.upperLabel_injective.eq_iff)

private theorem mem_horn_iff_not_superset {d : ℕ} (s : Lower n)
    (x : (Δ[s.dim] : SSet.{u}) _⦋d⦌) :
    x ∈ (horn s.dim s.pivotIndex).obj (op ⦋d⦌) ↔
      ¬ s.val ⊆ chain (s.cell.app (op ⦋d⦌) x) := by
  rw [mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨i, hi, him⟩ hs
    have hv : s.upperLabel i ≠ s.offRow.pivot := by
      rw [← s.upperLabel_pivotIndex]
      exact fun e ↦ hi (s.upperLabel_injective e)
    have hv' := (Finset.mem_insert.mp (s.upperLabel_mem i)).resolve_left hv
    exact him ((s.mem_image_chain_iff x i).mp (hs hv'))
  · intro h
    classical
    obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp h
    obtain ⟨i, hi⟩ := s.upperLabel_surj v (Finset.mem_insert_of_mem hv)
    have he : i ≠ s.pivotIndex := by
      intro he
      rw [he, s.upperLabel_pivotIndex] at hi
      exact s.pivot_notMem (hi.symm ▸ hv)
    exact ⟨i, he, fun hm ↦ hv' (hi ▸ (s.mem_image_chain_iff x i).mpr hm)⟩

/-- The preimage of the actual earlier region along the current original
cell is the prescribed left horn, in every testing degree. -/
theorem region_preimage (s : Lower n) (S : Set (Lower n))
    (hbefore : ∀ p, p.rank < s.rank → p ∈ S)
    (hbound : ∀ p ∈ S, p.rank ≤ s.rank) (hn : s ∉ S) :
    (region S).preimage s.cell.{u} = horn s.dim s.pivotIndex := by
  ext ⟨⟨d⟩⟩ x
  change s.cell.app (op ⦋d⦌) x ∈ (region S).obj (op ⦋d⦌) ↔ _
  rw [mem_region_iff, mem_horn_iff_not_superset]
  let w := s.cell.app (op ⦋d⦌) x
  have hw : chain w ⊆ s.upper := s.map_chain_subset x
  constructor
  · rintro (⟨v, hv⟩ | ⟨p, hr, hsub⟩) hs
    · exact hv (Finset.union_subset_union (Finset.image_mono _ hs)
        (Finset.image_mono _ hs) (s.offRow.full v))
    · have hne : s ≠ p := fun he ↦ hn (he.symm ▸ hr)
      exact (not_lt_of_ge (hbound p hr)) (rank_lt hne (Finset.ssubset_iff_subset_ne.mpr
        ⟨hs.trans hsub, s.lower_ne_upper p⟩))
  · intro hs
    by_cases hbound : ∃ v, v ∉ intervalChainSupport (chain w)
    · exact Or.inl hbound
    · push Not at hbound
      have hoff : OffRow (chain w) :=
        ⟨chain_nested w, chain_valid w, hbound, fun hm ↦ s.upper_offRow.off (hw hm)⟩
      obtain ⟨p, hp, hwp⟩ := exists_pair hoff
      have hne : p ≠ s := by
        intro he
        change ¬ s.val ⊆ chain w at hs
        apply hs
        simpa only [he] using hp
      exact Or.inr ⟨p, hbefore p (rank_lt hne (Finset.ssubset_iff_subset_ne.mpr
        ⟨hp.trans hw, p.lower_ne_upper s⟩)), hwp⟩

theorem stage_preimage (s : Lower n) : s.stage.{u}.preimage s.cell = horn s.dim s.pivotIndex :=
  region_preimage s _ (fun _ h ↦ h) (fun _ h ↦ le_of_lt h) ((lt_irrefl s.rank) : ¬ s.rank < s.rank)

end Lower

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
