module

public import HigherToposTheory.Chapter7.WielandSumFiberApplication

/-!
# The exact comparison test for cohomology concentrated in degree zero

For HTT Warning 7.2.2.31, at most one nonzero class ensures that every
fiber vertex has the same evaluations as some source vertex.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SumFiber

open SeedKernel SeedCup SeedBasis VertexMix

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {E : Evaluated z}

/-- A functional read on at most one nonzero class is a vertex evaluation. -/
theorem reads_of_small (D : Split E) (u : PointH z 0) (hu : ∀ a, a = 0 ∨ a = u) :
    ReadsVertices D := by
  intro y
  have witness : ∃ x, ev (D.value 0 u) y = ev u x := by
    by_cases h : ev (D.value 0 u) y = 0
    · exact ⟨z, h.trans (ev_base u).symm⟩
    by_contra! he
    have zero : u = 0 := by
      apply ev_ext
      intro x
      rw [ev_zero]
      exact (show ∀ a b : ZMod 2, a ≠ 0 → a ≠ b → b = 0 by decide) _ _ h (he x)
    exact h (by rw [zero, value_zero, ev_zero])
  obtain ⟨x, hx⟩ := witness
  refine ⟨x, fun a => ?_⟩
  rcases hu a with rfl | rfl
  · rw [value_zero, ev_zero, ev_zero]
  · exact hx

/-- For an input with no positive pointed cohomology, the only obstruction
is the presence of two distinct nonzero classes in degree zero. -/
theorem kernel_iff_small (E : Evaluated z) (ho : ∀ k, 0 < k → Subsingleton (PointH z k)) :
    E.R.Kernel ↔ ∃ u : PointH z 0, ∀ a, a = 0 ∨ a = u := by
  refine ⟨small_of_kernel E, ?_⟩
  rintro ⟨u, hu⟩
  have : Finite (PointH z 0) := by
    apply Finite.of_surjective (fun b : Bool => if b then u else 0)
    intro a
    rcases hu a with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  obtain ⟨D⟩ := exists_split E
  exact (kernel_iff_reads D ho).mpr (reads_of_small D u hu)

end HigherToposTheory.WielandTower.SumFiber
