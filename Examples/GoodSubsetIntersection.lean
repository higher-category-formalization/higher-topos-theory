module

import HigherToposTheory.Chapter1.GoodSubsetIntersection

/-! A good enlargement of the seed can fail the intersection condition. The alternating
enlargement forces another element of the earlier set into the intersection. -/

namespace HigherToposTheory.Examples

open Set

private def good (B : Set (Fin 3)) : Prop :=
  (2 ∈ B → 0 ∈ B) ∧ (0 ∈ B → 1 ∈ B ∨ 2 ∈ B)

private def earlier : Set (Fin 3) := {0, 1}

example : good ({0, 2} : Set (Fin 3)) ∧ ¬ good ({0, 2} ∩ earlier) := by
  constructor
  · exact ⟨fun _ ↦ by simp, fun _ ↦ Or.inr (by simp)⟩
  · intro h
    have h₀ : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) ∩ earlier := by simp [earlier]
    rcases h.2 h₀ with h₁ | h₂
    · simp at h₁
    · simp [earlier] at h₂

private theorem good_iUnion (B : ℕ → Set (Fin 3)) (hB : ∀ n, good (B n)) :
    good (⋃ n, B n) := by
  constructor
  · intro h₂
    obtain ⟨n, hn⟩ := mem_iUnion.mp h₂
    exact mem_iUnion_of_mem n ((hB n).1 hn)
  · intro h₀
    obtain ⟨n, hn⟩ := mem_iUnion.mp h₀
    exact ((hB n).2 hn).elim
      (fun h₁ ↦ Or.inl (mem_iUnion_of_mem n h₁))
      (fun h₂ ↦ Or.inr (mem_iUnion_of_mem n h₂))

example : ∃ B : Set (Fin 3), ({2} : Set (Fin 3)) ⊆ B ∧ good B ∧ good (B ∩ earlier) ∧
    (1 : Fin 3) ∈ B ∩ earlier := by
  let : Fact (Cardinal.aleph.{0} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  have hEarlier : good earlier :=
    ⟨fun _ ↦ by simp [earlier], fun _ ↦ Or.inl (by simp [earlier])⟩
  obtain ⟨B, hSeed, _, _, hB, hInter⟩ :=
    exists_small_good_subset_with_good_intersection (τ := Cardinal.aleph.{0} 1) Cardinal.aleph0_lt_aleph_one good
      (fun f _ hf ↦ good_iUnion f hf)
      (fun U _ hU hSub _ ↦
        ⟨U, hSub, Subset.rfl, hasCardinalLT_of_finite U _ Cardinal.aleph0_lt_aleph_one.le, hU⟩)
      (A := univ) (A₀ := earlier) (S := {2})
      ⟨fun _ ↦ mem_univ _, fun _ ↦ Or.inl (mem_univ _)⟩ hEarlier
      (subset_univ _) (subset_univ _)
      (hasCardinalLT_of_finite _ _ Cardinal.aleph0_lt_aleph_one.le)
  have h₀ : (0 : Fin 3) ∈ B ∩ earlier := ⟨hB.1 (hSeed (by simp)), by simp [earlier]⟩
  exact ⟨B, hSeed, hB, hInter, (hInter.2 h₀).resolve_right (by simp [earlier])⟩

example : ¬ ({2} : Set (Fin 3)) ⊆ earlier := by
  intro h
  have h₂ : (2 : Fin 3) ∈ earlier := h (by simp)
  simp [earlier] at h₂

end HigherToposTheory.Examples
