module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic

/-!
# Splitting a shuffle sum at a step
-/

public section

namespace HigherToposTheory.WielandTower.Walk

open Finset

/-- Separate shuffles according to whether step `i` is horizontal.
In both sums, `succAboveEmb` restores the numbering of the other steps. -/
theorem split_at {G : Type} [AddCommMonoid G] {n : ℕ} (p : ℕ) (i : Fin (n + 1))
    (F : Finset (Fin (n + 1)) → G) :
    ∑ A ∈ (univ : Finset (Fin (n + 1))).powersetCard p, F A =
      (if p = 0 then 0 else
        ∑ A ∈ (univ : Finset (Fin n)).powersetCard (p - 1), F (insert i (A.map i.succAboveEmb))) +
      ∑ A ∈ (univ : Finset (Fin n)).powersetCard p, F (A.map i.succAboveEmb) := by
  cases p with
  | zero => simp
  | succ p =>
    have hi : i ∉ univ.map i.succAboveEmb := by simp
    have notMem {k : ℕ} {A : Finset (Fin (n + 1))}
        (h : A ∈ powersetCard k (univ.map i.succAboveEmb)) : i ∉ A :=
      fun ha => hi ((mem_powersetCard.mp h).1 ha)
    rw [Fin.univ_succAbove n i, cons_eq_insert, powersetCard_succ_insert hi,
      sum_union, sum_image, powersetCard_map, powersetCard_map, sum_map, sum_map]
    · simp [add_comm]
    · exact fun _ ha _ hb h => (insert_right_inj (notMem ha) (notMem hb)).mp h
    · refine disjoint_left.mpr fun A ha hb => notMem ha ?_
      obtain ⟨B, _, rfl⟩ := mem_image.mp hb
      exact mem_insert_self _ _

end HigherToposTheory.WielandTower.Walk
