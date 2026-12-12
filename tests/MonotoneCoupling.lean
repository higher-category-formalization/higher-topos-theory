import HigherToposTheory
import Mathlib.Tactic.NormNum

open Convexity HigherToposTheory.MonotoneCoupling

namespace MonotoneCouplingTests
noncomputable section

-- A zero middle coordinate, and cuts at 1/4 and 1/2.
private def s : StdSimplex ℝ (Fin 3) :=
  .duple 0 2 (s := 1/4) (t := 3/4) (by norm_num) (by norm_num) (by norm_num)

private def t : StdSimplex ℝ (Fin 2) :=
  .duple 0 1 (s := 1/2) (t := 1/2) (by norm_num) (by norm_num) (by norm_num)

example : (coupling s t).weights (2, 0) = 1/4 ∧
    (coupling s t).weights (2, 1) = 1/2 ∧ (coupling s t).weights (1, 1) = 0 := by
  norm_num [coupling_weights, weight, prefixSum, Finset.sum_filter, Fin.sum_univ_two,
    Fin.sum_univ_three, s, t, Finsupp.single_apply, min_def]

-- Ties of cumulative sums force the diagonal, even in the presence of zeros.
example : coupling s s = s.map (fun i ↦ (i, i)) := by
  let f : Fin 3 →o Fin 3 × Fin 3 := ⟨fun i ↦ (i, i), fun _ _ h ↦ ⟨h, h⟩⟩
  have h := map_eq_coupling s f
  change s.map (fun i ↦ (i, i)) = coupling (s.map id) (s.map id) at h
  simpa only [StdSimplex.map_id] using h.symm

-- The equal marginals admit a crossed joint distribution. It fails the
-- chain condition and differs from the unique monotone coupling.
private def crossed : StdSimplex ℝ (Fin 2 × Fin 2) :=
  .duple (0, 1) (1, 0) (s := 1/2) (t := 1/2) (by norm_num) (by norm_num) (by norm_num)

example : crossed.map Prod.fst = t ∧ crossed.map Prod.snd = t ∧ crossed ≠ coupling t t := by
  refine ⟨by simp [crossed, t], ?_, ?_⟩
  · apply StdSimplex.ext
    simp [crossed, t, add_comm]
  · intro h
    have hc := coupling_chain t t
    rw [← h] at hc
    have ha : (0, 1) ∈ crossed.weights.support := by
      norm_num [crossed, Finsupp.single_apply]
    have hb : (1, 0) ∈ crossed.weights.support := by
      norm_num [crossed, Finsupp.single_apply]
    rcases hc ha hb (by decide) with hab | hba
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) (Prod.le_def.mp hab.le).2
    · exact (by decide : ¬ (1 : Fin 2) ≤ 0) (Prod.le_def.mp hba.le).1

-- The raw version recovers the same vector without assuming its normalization.
example (w : (Fin 3 × Fin 2) →₀ ℝ) (hw : 0 ≤ w)
    (hc : IsChain (· ≤ ·) (w.support : Set (Fin 3 × Fin 2)))
    (hs : w.mapDomain Prod.fst = s.weights) (ht : w.mapDomain Prod.snd = t.weights) :
    w (2, 0) = 1/4 := by
  rw [(orderedCoupling_iff s t w).1 ⟨hw, hc, hs, ht⟩]
  norm_num [coupling_weights, weight, prefixSum, Finset.sum_filter, Fin.sum_univ_two,
    Fin.sum_univ_three, s, t, Finsupp.single_apply, min_def]

#print axioms HigherToposTheory.MonotoneCoupling.rectangle_eq_min
#print axioms HigherToposTheory.MonotoneCoupling.eq_coupling
#print axioms HigherToposTheory.MonotoneCoupling.existsUnique_coupling

end
end MonotoneCouplingTests
