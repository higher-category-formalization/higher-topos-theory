module

import HigherToposTheory.Chapter7.RealizedCoveringNerve
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# A moving fiber in a realized two-open cover

The opens are {0, 1} and {1, 2} inside the proper open {0, 1, 2} of a
discrete four-point space. The partition gives each member weight 1/2 at
the overlap, so the homotopy of the first vertex has weight 3/4 at time 1/2.
-/

open CategoryTheory Convexity Opposite TopologicalSpace
open scoped Simplicial unitInterval

namespace HigherToposTheory.Examples.RealizedCoveringNerve

open HigherToposTheory.RealizedCoveringNerve

noncomputable section

private abbrev X := TopCat.of (Fin 4)
private abbrev B : Set (Opens X) := Set.univ

private def U : Opens X := ⟨{x | x ≠ 3}, isOpen_discrete _⟩

private def cover (i : Fin 2) : B :=
  ⟨⟨{x | x = 1 ∨ x.val = 2 * i.val}, isOpen_discrete _⟩, Set.mem_univ _⟩

private theorem cover_le (i : Fin 2) : (cover i).1 ≤ U := by
  intro x hx
  change x ≠ 3
  change x = 1 ∨ x.val = 2 * i.val at hx
  intro h
  subst x
  fin_cases i <;> rcases hx with h | h <;> cases h

private theorem cover_covers (x : U) : ∃ i, (x : X) ∈ (cover i).1 := by
  obtain ⟨x, hx⟩ := x
  change x ≠ 3 at hx
  change ∃ i : Fin 2, x = 1 ∨ x.val = 2 * i.val
  fin_cases x
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨0, Or.inl rfl⟩
  · exact ⟨1, Or.inr rfl⟩
  · exact False.elim (hx rfl)

private theorem intersections : HasIntersections cover := fun _ _ ↦ Set.mem_univ _

private def φ (i : Fin 2) (x : U) : ℝ :=
  if (x : X) = 1 then 1 / 2 else if (x : X).val = 2 * i.val then 1 else 0

private theorem φ_sum (x : U) : ∑ᶠ i, φ i x = 1 := by
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  obtain ⟨x, hx⟩ := x
  change x ≠ 3 at hx
  fin_cases x
  · norm_num [φ]
  · norm_num [φ]
  · norm_num [φ, show (2 : Fin 4) ≠ 1 by decide]
  · exact False.elim (hx rfl)

private def partition : PartitionOfUnity (Fin 2) U where
  toFun i := ⟨φ i, continuous_of_discreteTopology⟩
  locallyFinite' := locallyFinite_of_finite _
  nonneg' i x := by
    change 0 ≤ φ i x
    unfold φ
    split <;> norm_num
    split <;> norm_num
  sum_eq_one' x _ := φ_sum x
  sum_le_one' x := (φ_sum x).le

private theorem subordinate : partition.IsSubordinate (coverOn cover) := by
  intro i x hx
  change x ∈ closure (Function.support (φ i)) at hx
  rw [(isClosed_discrete _).closure_eq] at hx
  change φ i x ≠ 0 at hx
  change (x : X) = 1 ∨ (x : X).val = 2 * i.val
  by_cases hi : (x : X) = 1
  · exact Or.inl hi
  · exact Or.inr (by
      by_contra h
      exact hx (by simp [φ, hi, h]))

private def overlapPoint : U := ⟨1, by change (1 : Fin 4) ≠ 3; decide⟩

private def vertex : Space cover :=
  RelativeRealization.ι _ (cover 0) ⦋0⦌
    (simplex cover ⦋0⦌ (OrderHom.const _ (0 : Fin 2)) (fun _ ↦ le_rfl))
    (⟨1, Or.inl rfl⟩, StdSimplex.single 0)

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- The two opens cover the proper open and have different generators. -/
theorem proper_two_open_cover :
    (cover 0).1 ≠ (cover 1).1 ∧ ∀ x : U, ∃ i, (x : X) ∈ (cover i).1 := by
  refine ⟨?_, cover_covers⟩
  intro h
  have hx : (0 : X) ∈ (cover 0).1 := Or.inr rfl
  rw [h] at hx
  change (0 : Fin 4) = 1 ∨ (0 : Fin 4).val = 2 * (1 : Fin 2).val at hx
  norm_num at hx

/-- The same base point has two different points along the actual homotopy. -/
theorem moving_fiber :
    projection cover cover_le vertex = overlapPoint ∧
    projection cover cover_le
      (homotopy cover partition intersections subordinate cover_le (vertex, half)) = overlapPoint ∧
    homotopy cover partition intersections subordinate cover_le (vertex, half) ≠ vertex := by
  have hv : projection cover cover_le vertex = overlapPoint := by
    apply Subtype.ext
    unfold vertex
    rw [projection_ι]
    rfl
  refine ⟨hv, (projection_homotopy cover partition intersections subordinate cover_le _ _).trans hv,
    ?_⟩
  · intro h
    have he := congrArg (fun z ↦ (weights cover z).weights (0 : Fin 2)) h
    have hw := weights_ι cover (cover 0) ⦋0⦌ (OrderHom.const (Fin 1) (0 : Fin 2))
      (fun _ ↦ le_rfl) (⟨1, Or.inl rfl⟩, StdSimplex.single 0)
    change weights cover vertex = _ at hw
    have hw0 : (weights cover vertex).weights (0 : Fin 2) = 1 := by
      rw [hw]
      simp
    have hp : partition 0 overlapPoint = 1 / 2 := by
      change φ 0 overlapPoint = 1 / 2
      simp [φ, overlapPoint]
    rw [homotopy_weight, hv, hw0, hp] at he
    norm_num [half] at he

end
end HigherToposTheory.Examples.RealizedCoveringNerve
