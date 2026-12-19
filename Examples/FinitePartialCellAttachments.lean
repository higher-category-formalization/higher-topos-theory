module

import HigherToposTheory.Chapter1.FinitePartialCellAttachments
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

open CategoryTheory Limits Simplicial SSet
open scoped Simplicial

noncomputable section

private abbrev discreteNaturals : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj ℕ

private abbrev emptyInclusion : ((⊥ : discreteNaturals.Subcomplex) : SSet.{0}) ⟶ discreteNaturals :=
  Subcomplex.ι ⊥

private abbrev attachment := (relativeCellComplex discreteNaturals).attachCells 0 (not_isMax 0)

private def vertex (n : ℕ) : attachment.ι where
  simplex := n
  nonDegenerate := by simp [nonDegenerate_zero]
  notMem := by simp

private def stageVertex (n : ℕ) : Δ[0] ⟶ discreteNaturals :=
  attachment.partialCell (↑({vertex n} : Finset attachment.ι) : Set attachment.ι)
      ⟨vertex n, Finset.mem_singleton_self _⟩ ≫
    attachment.finitePartialAttachmentCocone.ι.app {vertex n} ≫ (skeletonOfMono emptyInclusion 1).ι

private theorem stageVertex_label (n : ℕ) : SSet.yonedaEquiv (stageVertex n) = n := by
  erw [stageVertex, ← Category.assoc, attachment.partialCell_comp_finitePartialAttachmentCocone]
  change SSet.yonedaEquiv ((vertex n).ιSigmaStdSimplex ≫
    relativeCellComplexOfMono.b emptyInclusion 0 ≫ (skeletonOfMono emptyInclusion 1).ι) = n
  rw [(vertex n).ι_b_ι]
  exact Equiv.apply_symm_apply _ _

-- The degree-zero component of the skeletal filtration has infinitely many
-- original cells. Its first two vertices survive as distinct maps out of the
-- singleton stages of the finite-subfamily colimit.
example : Nonempty (IsColimit attachment.finitePartialAttachmentCocone) ∧
    stageVertex 0 ≠ stageVertex 1 := by
  refine ⟨⟨attachment.finitePartialAttachmentIsColimit⟩, fun h ↦ ?_⟩
  have labels := congrArg SSet.yonedaEquiv h
  rw [stageVertex_label, stageVertex_label] at labels
  exact Nat.zero_ne_one labels
