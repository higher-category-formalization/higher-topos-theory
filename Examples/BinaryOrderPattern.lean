module

import HigherToposTheory.Chapter7.BinaryOrderPattern
import Mathlib.Topology.Algebra.Ring.Real

open Set Topology HigherToposTheory.BinaryOrderPattern
namespace BinaryOrderPatternExamples

example : IsQuotientMap (cmp (M:=ℝ)) := quotient_cmp
example : frontier ({(p : ℝ × ℝ) | p.1 < p.2}) = {p | p.1 = p.2} := by
  convert frontier_strict_predicate (M:=ℝ) (by decide : Pattern.less ≠ .equal) using 2
  ext ⟨a,b⟩; exact (cmp_less a b).symm
example : frontier ({(p : ℝ × ℝ) | p.2 < p.1}) = {p | p.1 = p.2} := by
  convert frontier_strict_predicate (M:=ℝ) (by decide : Pattern.greater ≠ .equal) using 2
  ext ⟨a,b⟩; exact (cmp_greater a b).symm

/-- Keep the two generic points distinct: neither specializes to the other,
even though each specializes to the equality point. -/
example : Pattern.less ∉ closure ({Pattern.greater} : Set Pattern) ∧
    Pattern.greater ∉ closure ({Pattern.less} : Set Pattern) ∧
    Pattern.equal ∈ closure ({Pattern.less} : Set Pattern) ∧
    Pattern.equal ∈ closure ({Pattern.greater} : Set Pattern) := by simp [mem_closure_pattern]

/-- An actual affine witness on a translated, reversed normalized pair. -/
example : ∃ e : ℝ ≃o ℝ, e 1 = 17 ∧ e 0 = -5 := by
  obtain ⟨e,h⟩ := exists_orderIso_sample ((17,-5) : ℝ × ℝ)
  refine ⟨e,?_⟩
  have hg : HigherToposTheory.BinaryOrderPattern.cmp ((17,-5) : ℝ × ℝ) = .greater := (cmp_greater _ _).mpr (by norm_num)
  rw [hg] at h
  exact Prod.mk.inj h

/-- Realized strict-branch invariance is exercised on the comparison map itself. -/
example : IsEmbedding (cmp (M:=ℝ) ∘ sample) := by
  have hv (e : ℝ ≃o ℝ) (p : ℝ × ℝ) : cmp (Prod.map e e p) = cmp p := by simp [HigherToposTheory.BinaryOrderPattern.cmp]
  exact (realized_retract (cmp (M:=ℝ)) id continuous_cmp hv
    ⟨singleton_open (by decide),singleton_open (by decide)⟩ (fun _ ↦ rfl)).2.2
/-- The actual coarse quotient satisfies the comparison criterion, on both
the forward and inverse maps; we do not use the fine T1 topology here. -/
noncomputable def realPatternReceiver : Pattern ≃ₜ Pattern :=
  realizedHomeomorph (cmp (M:=ℝ)) id continuous_cmp
    (fun _ _ ↦ by simp [HigherToposTheory.BinaryOrderPattern.cmp])
    ⟨singleton_open (by decide),singleton_open (by decide)⟩ (fun _ ↦ rfl)
    (fun s ↦ ⟨s,cmp_sample s⟩)

example (s : Pattern) : realPatternReceiver s = s ∧ realPatternReceiver.symm s = s :=
  ⟨cmp_sample s,rfl⟩

end BinaryOrderPatternExamples

namespace BinaryOrderPatternExamples
open Set Topology HigherToposTheory.BinaryOrderPattern

/-- The normalized representatives are not a continuous section into the original product topology. -/
theorem sample_not_continuous_real : ¬ Continuous (sample (K:=ℝ)) := by
  intro hc
  let V : Set (ℝ × ℝ) := {p | p.1 < 1}
  have hV : IsOpen V := isOpen_lt continuous_fst continuous_const
  have hU : IsOpen (sample (K:=ℝ) ⁻¹' V) := (continuous_def.mp hc) V hV
  have he : Pattern.equal ∈ sample (K:=ℝ) ⁻¹' V := by
    change (0 : ℝ) < 1
    norm_num
  have hAll : sample (K:=ℝ) ⁻¹' V = Set.univ :=
    ((isOpen_iff _).mp hU).resolve_left (fun h ↦ h he)
  have hg : Pattern.greater ∈ sample (K:=ℝ) ⁻¹' V := by
    rw [hAll]
    exact mem_univ _
  change (1 : ℝ) < 1 at hg
  exact (lt_irrefl (1 : ℝ)) hg

/-- The strict branches are a proper dense subset in the coarse topology,
so density there cannot replace the separate fine T1 hypothesis. -/
theorem strict_branches_dense_proper :
    Dense ({Pattern.less, Pattern.greater} : Set Pattern) ∧
      ({Pattern.less, Pattern.greater} : Set Pattern) ≠ Set.univ := by
  constructor
  · intro p
    cases p with
    | less => exact subset_closure (by simp)
    | equal =>
      exact mem_closure_pattern.mpr (Or.inr ⟨rfl, ⟨Pattern.less, by simp⟩⟩)
    | greater => exact subset_closure (by simp)
  · intro h
    have he : Pattern.equal ∈ ({Pattern.less, Pattern.greater} : Set Pattern) := by
      rw [h]
      exact mem_univ _
    simp at he
end BinaryOrderPatternExamples
