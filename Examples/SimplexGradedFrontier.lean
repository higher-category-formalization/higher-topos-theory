import HigherToposTheory.Chapter7.SimplexGradedFrontier

open Set Topology Convexity
open HigherToposTheory.SimplexFrontier
open HigherToposTheory.GradedFrontier

namespace SimplexGradedFrontierExamples
noncomputable section

/-- A point in the relative interior of the bottom edge of the triangle. -/
def edgeMid : StdSimplex ℝ (Fin 3) :=
  StdSimplex.duple 0 1 (s := (1:ℝ)/2) (t := (1:ℝ)/2) (by norm_num) (by norm_num) (by norm_num)

theorem support_edgeMid : edgeMid.weights.support = {0,1} := by
  ext i
  fin_cases i <;> norm_num [edgeMid,Finsupp.mem_support_iff,Finsupp.single_apply,Fin.ext_iff]

/-- Both incident vertices are on the closure of the edge, but the third is not. -/
theorem edge_closure_vertices (i : Fin 3) :
    StdSimplex.single (R:=ℝ) i ∈ closure (openFace edgeMid.weights.support) ↔ i = 0 ∨ i = 1 := by
  rw [closure_openFace]
  change (StdSimplex.single (R:=ℝ) i).weights.support ⊆ edgeMid.weights.support ↔ _
  simp [support_edgeMid]

/-- A real strict drop on the entire closed edge: the trace of its relative
interior has rank exactly one; the edge itself has rank exactly two. -/
theorem edge_trace_ranks :
    faceStrata.rank (closedFace edgeMid.weights.support) = 2 ∧
      faceStrata.rank (trace (closedFace edgeMid.weights.support) (openFace edgeMid.weights.support)) = 1 := by
  have hclose := closure_openFace edgeMid
  have hinc : (StdSimplex.single (R:=ℝ) (0 : Fin 3)) ∈ closure (openFace edgeMid.weights.support) :=
    (edge_closure_vertices _).mpr (Or.inl rfl)
  have hclosed : (StdSimplex.single (R:=ℝ) (0 : Fin 3)) ∈ closedFace edgeMid.weights.support := hclose ▸ hinc
  have hmid : edgeMid ∈ closedFace edgeMid.weights.support := fun _ h ↦ h
  have hr : faceStrata.rank (closedFace edgeMid.weights.support) = 2 := by
    apply Nat.le_antisymm
    · apply (faceStrata.rank_le_iff _ _).mpr
      intro x hx
      have h := Finset.card_le_card (show x.weights.support ⊆ edgeMid.weights.support from hx)
      rw [support_edgeMid] at h
      have htwo : ({0, 1} : Finset (Fin 3)).card = 2 := rfl
      change x.weights.support.card - 1 < 2
      omega
    · by_contra! h
      have ht := (faceStrata.rank_le_iff _ 1).mp (by omega) edgeMid hmid
      change edgeMid.weights.support.card - 1 < 1 at ht
      rw [support_edgeMid] at ht
      norm_num at ht
  refine ⟨hr, Nat.le_antisymm ?_ ?_⟩
  · have hd := faceRank_relative_drop (closedFace edgeMid.weights.support) {edgeMid.weights.support}
      (by rw [hr]; decide)
    change faceStrata.rank (trace (closedFace edgeMid.weights.support) (openFace edgeMid.weights.support)) < _ at hd
    omega
  · have htrace : StdSimplex.single (R:=ℝ) (0 : Fin 3) ∈ trace (closedFace edgeMid.weights.support) (openFace edgeMid.weights.support) := by
      rw [trace_eq]
      refine ⟨hclosed, ?_,subset_closure ⟨?_,hclosed⟩⟩
      · apply closure_mono (s := openFace edgeMid.weights.support) _ hinc
        intro y hy
        exact ⟨hy,(show y.weights.support = edgeMid.weights.support from hy).le⟩
      · change ¬(StdSimplex.single (R:=ℝ) (0 : Fin 3)).weights.support = edgeMid.weights.support
        rw [support_edgeMid,StdSimplex.weights_single,Finsupp.support_single _ (one_ne_zero' ℝ)]
        decide
    by_contra! h
    have hz := (faceStrata.rank_zero_iff (trace (closedFace edgeMid.weights.support) (openFace edgeMid.weights.support))).mp (Nat.eq_zero_of_le_zero (by omega))
    rw [hz] at htrace
    exact htrace
end
end SimplexGradedFrontierExamples
