module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedChainMatching
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Fin.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

abbrev Vertex (n : ℕ) := Fin (n + 1) × Fin (n + 1)

def precedes {n : ℕ} (x y : Vertex n) : Prop := y.1 ≤ x.1 ∧ x.2 ≤ y.2

structure OffRow {n : ℕ} (s : Finset (Vertex n)) : Prop where
  nested : ∀ x ∈ s, ∀ y ∈ s, precedes x y ∨ precedes y x
  valid : ∀ x ∈ s, x.1 ≤ x.2
  full : ∀ i, i ∈ intervalChainSupport s
  off : (0, 0) ∉ s

namespace OffRow

variable {n : ℕ} {s t : Finset (Vertex n)}

theorem nonempty (h : OffRow s) : s.Nonempty := by
  rcases Finset.mem_union.mp (h.full 0) with hs | hs
  · obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hs
    exact ⟨x, hx⟩
  · obtain ⟨x, hx, _⟩ := Finset.mem_image.mp hs
    exact ⟨x, hx⟩

def rightMin (h : OffRow s) : Fin (n + 1) :=
  (s.image Prod.snd).min' (h.nonempty.image _)

theorem rightMin_mem (h : OffRow s) : h.rightMin ∈ s.image Prod.snd :=
  Finset.min'_mem _ _

theorem rightMin_le (h : OffRow s) {x : Vertex n} (hx : x ∈ s) :
    h.rightMin ≤ x.2 :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)

theorem fst_le_rightMin (h : OffRow s) {x : Vertex n} (hx : x ∈ s) :
    x.1 ≤ h.rightMin := by
  obtain ⟨y, hy, hmy⟩ := Finset.mem_image.mp h.rightMin_mem
  rcases h.nested x hx y hy with hxy | hyx
  · rw [← hmy]
    exact (h.valid x hx).trans hxy.2
  · rw [← hmy]
    exact hyx.1.trans (h.valid y hy)

theorem rightMin_pos (h : OffRow s) : 0 < h.rightMin.val := by
  by_contra! he
  obtain ⟨y, hy, hmy⟩ := Finset.mem_image.mp h.rightMin_mem
  have h0 : y.2 = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
  have h1 : y.1 = 0 := by
    have hy' := h.valid y hy
    rw [h0] at hy'
    exact le_antisymm hy' (Fin.zero_le _)
  have he : y = (0, 0) := Prod.ext h1 h0
  exact h.off (he ▸ hy)

def predecessor (h : OffRow s) : Fin (n + 1) :=
  ⟨h.rightMin.val - 1, by have := h.rightMin.isLt; omega⟩

theorem predecessor_lt (h : OffRow s) : h.predecessor < h.rightMin := by
  have := h.rightMin_pos
  change h.rightMin.val - 1 < h.rightMin.val
  omega

theorem le_predecessor (h : OffRow s) {i : Fin (n+1)} (hi : i < h.rightMin) :
    i ≤ h.predecessor := by
  change i.val ≤ h.rightMin.val - 1
  change i.val < h.rightMin.val at hi
  omega

theorem pred_mem (h : OffRow s) : h.predecessor ∈ s.image Prod.fst := by
  rcases Finset.mem_union.mp (h.full h.predecessor) with hh | hh
  · exact hh
  · obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp hh
    exact ((h.rightMin_le hx).not_gt (hxp.symm ▸ h.predecessor_lt)).elim

def stepRights (h : OffRow s) : Finset (Fin (n + 1)) :=
  (s.filter fun x ↦ x.1 = h.predecessor).image Prod.snd

theorem stepRights_nonempty (h : OffRow s) : h.stepRights.Nonempty := by
  obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp h.pred_mem
  exact ⟨x.2, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hxp⟩, rfl⟩⟩

def stepRight (h : OffRow s) : Fin (n + 1) := h.stepRights.min' h.stepRights_nonempty

theorem step_mem (h : OffRow s) : (h.predecessor, h.stepRight) ∈ s := by
  obtain ⟨x, hx, hxr⟩ := Finset.mem_image.mp (Finset.min'_mem _ h.stepRights_nonempty)
  obtain ⟨hxs, hxp⟩ := Finset.mem_filter.mp hx
  have he : x = (h.predecessor, h.stepRight) := Prod.ext hxp hxr
  exact he ▸ hxs

theorem stepRight_le (h : OffRow s) {x : Vertex n} (hx : x ∈ s) (hp : x.1 = h.predecessor) :
    h.stepRight ≤ x.2 :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hp⟩, rfl⟩)

def pivot (h : OffRow s) : Vertex n := (h.rightMin, h.stepRight)

theorem pivot_precedes_step (h : OffRow s) :
    precedes h.pivot (h.predecessor, h.stepRight) ∧ h.pivot ≠ (h.predecessor, h.stepRight) :=
  ⟨⟨h.predecessor_lt.le, le_rfl⟩, fun e ↦ h.predecessor_lt.ne (congrArg Prod.fst e).symm⟩

theorem comparable_pivot (h : OffRow s) {x : Vertex n} (hx : x ∈ s) :
    precedes x h.pivot ∨ precedes h.pivot x := by
  by_cases he : x.1 = h.rightMin
  · left
    exact ⟨he.ge, (h.nested x hx _ h.step_mem).elim (fun e ↦ e.2)
      (fun e ↦ (h.predecessor_lt.not_ge (he ▸ e.1)).elim)⟩
  · right
    have hxlt := lt_of_le_of_ne (h.fst_le_rightMin hx) he
    refine ⟨hxlt.le, ?_⟩
    by_cases hp : x.1 = h.predecessor
    · exact h.stepRight_le hx hp
    · have hxp := lt_of_le_of_ne (h.le_predecessor hxlt) hp
      exact (h.nested x hx _ h.step_mem).elim (fun e ↦ (hxp.not_ge e.1).elim) (fun e ↦ e.2)

theorem rightMin_anti (hs : OffRow s) (ht : OffRow t) (h : s ⊆ t) :
    ht.rightMin ≤ hs.rightMin :=
  Finset.min'_subset _ (Finset.image_mono _ h)

theorem predecessor_eq (hs : OffRow s) (ht : OffRow t) (h : hs.rightMin = ht.rightMin) :
    hs.predecessor = ht.predecessor :=
  Fin.ext (congrArg (fun i : Fin (n + 1) ↦ i.val - 1) h)

theorem stepRight_anti (hs : OffRow s) (ht : OffRow t) (h : s ⊆ t)
    (hr : hs.rightMin = ht.rightMin) : ht.stepRight ≤ hs.stepRight := by
  apply ht.stepRight_le (h hs.step_mem)
  exact hs.predecessor_eq ht hr

theorem insert_pivot (h : OffRow s) : OffRow (insert h.pivot s) where
  nested := by
    intro x hx y hy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Or.inl ⟨le_rfl, le_rfl⟩
      · exact (h.comparable_pivot hy).symm
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact h.comparable_pivot hx
      · exact h.nested _ hx _ hy
  valid := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h.rightMin_le (x := (h.predecessor, h.stepRight)) h.step_mem
    · exact h.valid _ hx
  full := fun i ↦ Finset.union_subset_union (Finset.image_mono _ (Finset.subset_insert _ _))
    (Finset.image_mono _ (Finset.subset_insert _ _)) (h.full i)
  off := by
    intro hh
    rcases Finset.mem_insert.mp hh with he | he
    · have hz := congrArg (fun x : Vertex n ↦ x.1.val) he
      have hp := h.rightMin_pos
      change 0 = h.rightMin.val at hz
      omega
    · exact h.off he

theorem erase_pivot (h : OffRow s) : OffRow (s.erase h.pivot) where
  nested := fun _ hx _ hy ↦ h.nested _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy)
  valid := fun _ hx ↦ h.valid _ (Finset.mem_of_mem_erase hx)
  full := by
    intro i
    change i ∈ intervalChainSupport (s.erase (h.rightMin, h.stepRight))
    rw [intervalChainSupport_erasePivot h.predecessor_lt.ne.symm h.step_mem h.rightMin_mem]
    exact h.full i
  off := fun hh ↦ h.off (Finset.mem_of_mem_erase hh)

theorem rightMin_insert (h : OffRow s) : h.insert_pivot.rightMin = h.rightMin := by
  apply le_antisymm (h.rightMin_anti h.insert_pivot (Finset.subset_insert _ _))
  apply Finset.le_min'
  intro r hr
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact h.rightMin_le (x := (h.predecessor, h.stepRight)) h.step_mem
  · exact h.rightMin_le hx

theorem rightMin_erase (h : OffRow s) : h.erase_pivot.rightMin = h.rightMin := by
  have hp := h.pivot_precedes_step.2
  apply le_antisymm _ (h.erase_pivot.rightMin_anti h (Finset.erase_subset _ _))
  obtain ⟨x, hx, hxm⟩ := Finset.mem_image.mp h.rightMin_mem
  by_cases he : x = h.pivot
  · have hem : h.stepRight = h.rightMin := (congrArg Prod.snd he).symm.trans hxm
    calc
      h.erase_pivot.rightMin ≤ h.stepRight :=
        h.erase_pivot.rightMin_le (Finset.mem_erase.mpr ⟨hp.symm, h.step_mem⟩)
      _ = h.rightMin := hem
  · exact hxm ▸ h.erase_pivot.rightMin_le (Finset.mem_erase.mpr ⟨he, hx⟩)

theorem stepRight_insert (h : OffRow s) : h.insert_pivot.stepRight = h.stepRight := by
  apply le_antisymm (h.stepRight_anti h.insert_pivot (Finset.subset_insert _ _) h.rightMin_insert.symm)
  apply Finset.le_min'
  intro k hk
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
  have hep := h.insert_pivot.predecessor_eq h h.rightMin_insert
  rw [hep] at hx₂
  rcases Finset.mem_insert.mp hx₁ with rfl | hx₁
  · exact (h.predecessor_lt.ne hx₂.symm).elim
  · exact h.stepRight_le hx₁ hx₂

theorem stepRight_erase (h : OffRow s) : h.erase_pivot.stepRight = h.stepRight := by
  apply le_antisymm _ (h.erase_pivot.stepRight_anti h (Finset.erase_subset _ _) h.rightMin_erase)
  exact h.erase_pivot.stepRight_le
    (Finset.mem_erase.mpr ⟨h.pivot_precedes_step.2.symm, h.step_mem⟩)
    (h.erase_pivot.predecessor_eq h h.rightMin_erase).symm

@[simp] theorem pivot_insert (h : OffRow s) : h.insert_pivot.pivot = h.pivot :=
  Prod.ext h.rightMin_insert h.stepRight_insert

@[simp] theorem pivot_erase (h : OffRow s) : h.erase_pivot.pivot = h.pivot :=
  Prod.ext h.rightMin_erase h.stepRight_erase

end OffRow

/-- The smaller member of a matched pair of full-support off-row chains. -/
def Lower (n : ℕ) := {s : Finset (Vertex n) // ∃ h : OffRow s, h.pivot ∉ s}

namespace Lower

variable {n : ℕ}

theorem offRow (s : Lower n) : OffRow s.val := s.property.choose

theorem pivot_notMem (s : Lower n) : s.offRow.pivot ∉ s.val := s.property.choose_spec

def upper (s : Lower n) : Finset (Vertex n) := insert s.offRow.pivot s.val

theorem upper_offRow (s : Lower n) : OffRow s.upper := s.offRow.insert_pivot

theorem rank_decreases {s t : Lower n} (hne : s ≠ t) (h : s.val ⊂ t.upper) :
    t.offRow.rightMin < s.offRow.rightMin ∨
      s.offRow.rightMin = t.offRow.rightMin ∧
      (t.offRow.stepRight < s.offRow.stepRight ∨
        s.offRow.stepRight = t.offRow.stepRight ∧ s.val.card < t.val.card) := by
  have hr := s.offRow.rightMin_anti t.upper_offRow h.le
  change t.offRow.insert_pivot.rightMin ≤ s.offRow.rightMin at hr
  rw [t.offRow.rightMin_insert] at hr
  rcases lt_or_eq_of_le hr with hr | hr
  · exact Or.inl hr
  · refine Or.inr ⟨hr.symm, ?_⟩
    have hj := s.offRow.stepRight_anti t.upper_offRow h.le (hr.symm.trans t.offRow.rightMin_insert.symm)
    change t.offRow.insert_pivot.stepRight ≤ s.offRow.stepRight at hj
    rw [t.offRow.stepRight_insert] at hj
    rcases lt_or_eq_of_le hj with hj | hj
    · exact Or.inl hj
    · refine Or.inr ⟨hj.symm, ?_⟩
      have hp : s.offRow.pivot = t.offRow.pivot := Prod.ext hr.symm hj.symm
      have hst : s.val ⊆ t.val := by
        intro x hx
        rcases Finset.mem_insert.mp (h.le hx) with rfl | hx'
        · exact (s.pivot_notMem (hp.symm ▸ hx)).elim
        · exact hx'
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hst, fun e ↦ hne (Subtype.ext e)⟩)

end Lower

end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
