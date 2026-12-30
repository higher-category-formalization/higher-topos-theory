module

import HigherToposTheory.Chapter7.OrderComparisonFrontiers

open Set Topology
open HigherToposTheory.OrderComparisonFrontiers
namespace OrderComparisonFrontiersExamples

variable {M : Type*} [LinearOrder M] [TopologicalSpace M] [OrderTopology M]

/-- With two free coordinates, imposing coincidence is a moving diagonal, not a point. -/
example (a : M) :
    let P := Flat.total Bool M
    let h : ∀ i, (Sum.inl true : Term Bool M) = .inl i → i ∈ P.free ∧ i ≠ false :=
      fun i hi ↦ by cases hi; simp [P, Flat.total]
    (fun _ : Bool ↦ a) ∈ (P.impose false (.inl true) h).carrier := by
  intro P h
  apply (P.mem_impose_iff false (by simp [P, Flat.total]) _ h _).2
  exact ⟨fun _ ↦ rfl, rfl⟩

/-- The corresponding chart contains no off-diagonal pair. -/
example (x : Bool → M) (hne : x false ≠ x true) :
    let P := Flat.total Bool M
    let h : ∀ i, (Sum.inl true : Term Bool M) = .inl i → i ∈ P.free ∧ i ≠ false :=
      fun i hi ↦ by cases hi; simp [P, Flat.total]
    x ∉ (P.impose false (.inl true) h).carrier := by
  intro P h hx
  exact hne ((P.mem_impose_iff false (by simp [P, Flat.total]) _ h x).1 hx).2

/-- A non-coordinatewise 3-variable formula: x₀ < x₁ or x₂ ≥ c. -/
example [Infinite M] (c : M) :
    rank (Subtype.val '' frontier ((Subtype.val : ↥(univ : Set (Fin 3 → M)) → (Fin 3 → M)) ⁻¹'
        (cut (I := Fin 3) (M := M) (.inl 0) (.inl 1) ∪ (cut (I := Fin 3) (.inl 2) (.inr c))ᶜ))) ≤ 3 := by
  have h : OrderCut (Fin 3) M (cut (.inl 0) (.inl 1) ∪ (cut (.inl 2) (.inr c))ᶜ) := (OrderCut.atom (.inl 0) (.inl 1)).union
    ((OrderCut.atom (.inl 2) (.inr c)).compl)
  have full : rank (univ : Set (Fin 3 → M)) = 4 := by simpa using
    (rank_univ (I := Fin 3) (M := M))
  have step := h.rank_strict_drop univ (by omega)
  omega

/-- A comparison restricts to the empty set on its diagonal before taking a frontier. -/
example :
    frontier ((fun (m : M) (_ : Bool) ↦ m) ⁻¹' cut (.inl false) (.inl true)) = ∅ := by
  have h : ((fun (m : M) (_ : Bool) ↦ m) ⁻¹' cut (.inl false) (.inl true)) = ∅ := by
    ext m; simp [cut, valAt]
  rw [h, frontier_empty]

end OrderComparisonFrontiersExamples
