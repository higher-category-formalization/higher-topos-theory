module

import HigherToposTheory.Chapter1.LowerStageOrderRefinement

/-! Two lower stages of a four-vertex chain, refining it by isolating vertex one. -/

open HigherToposTheory

namespace LowerStageOrderRefinementExample

private abbrev stage (j : Fin 2) : Set (Fin 4) := {a | a.val ≤ 2 + j.val}

private def comparison (a b : Fin 4) : Prop :=
  a = b ∨ (a ≠ 1 ∧ b ≠ 1 ∧ a ≤ b)

private theorem comparison_refines {a b : Fin 4} (h : comparison a b) : a ≤ b := by
  rcases h with e | ⟨_, _, h⟩
  · exact le_of_eq e
  · exact h

private def stages : LowerStageOrderRefinement stage where
  monotone := fun _ _ h _ ha ↦ ha.trans (Nat.add_le_add_left h 2)
  isLower _ := fun _ _ hab hb ↦ Nat.le_trans hab hb
  cover a := ⟨1, Nat.le_of_lt_succ a.isLt⟩
  order _ := {
    le a b := comparison a.val b.val
    lt a b := comparison a.val b.val ∧ ¬ comparison b.val a.val
    le_refl _ := Or.inl rfl
    le_trans a b c hab hbc := by
      rcases hab with e | ⟨ha, hb, hab⟩
      · exact e.symm ▸ hbc
      rcases hbc with e | ⟨_, hc, hbc⟩
      · exact e ▸ (Or.inr ⟨ha, hb, hab⟩ :
          comparison a.val b.val)
      · exact Or.inr ⟨ha, hc, hab.trans hbc⟩
    le_antisymm _ _ hab hba :=
      Subtype.ext (le_antisymm (comparison_refines hab) (comparison_refines hba))
  }
  refines := comparison_refines
  compatible _ _ _ := Iff.rfl

private def old (a : Fin 4) (ha : a.val ≤ 2) : stages.AtStage 0 :=
  (stages.stageEquiv 0).symm ⟨a, ha⟩

private def earlierZero : stages.AtStage 0 := old 0 (by decide)
private def earlierTwo : stages.AtStage 0 := old 2 (by decide)

private def predecessorOfTwo : Set.Iio earlierTwo :=
  ⟨earlierZero, lt_of_le_of_ne
    (show earlierZero ≤ earlierTwo from
      (show comparison 0 2 from Or.inr ⟨by decide, by decide, by decide⟩))
    (by
      intro e
      have h := congrArg (fun a : stages.AtStage 0 ↦ (stages.stageEquiv 0 a).val)
        (show earlierZero = earlierTwo from e)
      change (0 : Fin 4) = 2 at h
      exact (by decide : (0 : Fin 4) ≠ 2) h)⟩

/-- The later lower stage adds vertex three, with a comparison from vertex two. -/
example : (3 : Fin 4) ∉ stage 0 ∧ (3 : Fin 4) ∈ stage 1 ∧
    stages.vertexEquiv.symm 2 ≤ stages.vertexEquiv.symm 3 := by
  refine ⟨by decide, by decide, ?_⟩
  change stages.comparable 2 3
  exact ⟨1, by decide, by decide, Or.inr ⟨by decide, by decide, by decide⟩⟩

/-- The original comparison from vertex one to vertex two is removed by the refinement. -/
example : (1 : Fin 4) ≤ 2 ∧ ¬ stages.vertexEquiv.symm 1 ≤ stages.vertexEquiv.symm 2 := by
  refine ⟨by decide, ?_⟩
  change ¬ stages.comparable 1 2
  intro h
  have h' : comparison 1 2 :=
    (stages.comparable_iff_stage (j := 0) ⟨1, by decide⟩ ⟨2, by decide⟩).mp h
  rcases h' with h' | ⟨h', _, _⟩
  · exact (by decide : (1 : Fin 4) ≠ 2) h'
  · exact h' rfl

/-- The genuine strict predecessor at vertex two is preserved with its original vertex. -/
example :
    stages.vertexEquiv (stages.predecessorOrderIso 0 earlierTwo predecessorOfTwo).val = 0 := by
  rw [stages.vertexEquiv_predecessorOrderIso]
  rfl

/-- Every global predecessor of the retained vertex is recovered by the earlier-stage inverse. -/
example (b : Set.Iio (stages.stageOrderIso 0 earlierTwo).val) :
    (stages.stageEquiv 0 ((stages.predecessorOrderIso 0 earlierTwo).symm b).val).val =
      stages.vertexEquiv b.val :=
  rfl

end LowerStageOrderRefinementExample
