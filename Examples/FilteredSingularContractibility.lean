module

import HigherToposTheory.Chapter7.FilteredSingularContractibility

/-!
# A tower with no uniform collapsing stage

The discrete space of natural numbers maps to itself by predecessor.
Every point eventually reaches zero. Each transition is surjective and
no transition is constant. The singular colimit is weakly contractible.
-/

open CategoryTheory Limits HigherToposTheory

namespace FilteredSingularExamples

private abbrev predTower : ℕ ⥤ TopCat.{0} where
  obj _ := TopCat.of ℕ
  map {n m} _ := TopCat.ofHom ⟨fun x : ℕ ↦ x - (m - n), continuous_of_discreteTopology⟩
  map_id n := by
    ext x
    exact congrArg (x - ·) (Nat.sub_self n)
  map_comp {n m l} f g := by
    ext x
    change (x : ℕ) - (l - n) = x - (m - n) - (l - m)
    rw [Nat.sub_sub]
    congr 1
    have hnm := leOfHom f
    have hml := leOfHom g
    omega

example {n m : ℕ} (f : n ⟶ m) : Function.Surjective (predTower.map f) := by
  intro x
  exact ⟨(x : ℕ) + (m - n), Nat.add_sub_cancel _ _⟩

example {n m : ℕ} (f : n ⟶ m) :
    ∃ x y : predTower.obj n, predTower.map f x ≠ predTower.map f y := by
  refine ⟨(0 : ℕ), (m - n) + 1, ?_⟩
  change 0 - (m - n) ≠ (m - n) + 1 - (m - n)
  omega

example : IsWeaklyContractible (colimit (predTower ⋙ TopCat.toSSet)) := by
  refine isWeaklyContractible_colimit_singular_of_eventually_null predTower
    (fun _ ↦ (0 : ℕ)) ?_ ?_
  · intro n x
    refine ⟨n + (x : ℕ), homOfLE (Nat.le_add_right _ _), ?_⟩
    change Joined ((x : ℕ) - (n + x - n)) 0
    rw [Nat.add_sub_cancel_left, Nat.sub_self]
  · intro n j a
    have hfin : (Set.range (a.val : _ → ℕ)).Finite :=
      (isCompact_range a.val.continuous).finite_of_discrete
    obtain ⟨k, hk⟩ := hfin.bddAbove
    refine ⟨n + k, homOfLE (Nat.le_add_right _ _), ?_⟩
    suffices postcomposeGenLoop (predTower.map (homOfLE (Nat.le_add_right n k))).hom a =
        GenLoop.const by
      rw [this]
    apply GenLoop.ext
    intro t
    change (a.val t : ℕ) - (n + k - n) = 0 - (n + k - n)
    rw [Nat.zero_sub, Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (hk ⟨t, rfl⟩)]

end FilteredSingularExamples
