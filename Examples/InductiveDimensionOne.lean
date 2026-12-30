module

import HigherToposTheory.Chapter7.InductiveDimensionOne

open Set TopologicalSpace HigherToposTheory HigherToposTheory.InductiveDimension

universe u

/-- The public comparison can be applied without first supplying compactness or a finite cover. -/
example {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    (hs : HasSmallInductiveDimLE X 1) : HasLargeInductiveDimLE X 1 :=
  small_one_iff_large_one.mp hs

/-- Recover the clopen separator from a countably infinite closed cover of a discrete space. -/
example (A B : Set ℕ) (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B) :
    ∃ U : Set ℕ, IsClopen U ∧ A ⊆ U ∧ B ⊆ Uᶜ := by
  let C : ℕ → Set ℕ := fun n => {n}
  have hz (n : ℕ) : HasLargeInductiveDimLE (C n) 0 := by
    apply sep0_iff_large_zero.mp
    intro K W _ _ d
    exact ⟨K, ⟨isClosed_discrete _, isOpen_discrete _⟩, Set.Subset.rfl, fun _ hw hk =>
      Set.disjoint_left.mp d hk hw⟩
  apply sep0_iff_large_zero.mpr (large_zero_of_countable_closed_cover C
    (fun n => isClosed_singleton) (fun n _ => Set.mem_iUnion.mpr ⟨n, rfl⟩) hz) A B ha hb hd
