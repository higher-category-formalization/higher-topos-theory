module

import HigherToposTheory.Chapter1.RelativeCellAttachmentDiagram
import Mathlib.CategoryTheory.Limits.Lattice

/-! A three-step relative cell complex with an empty middle attachment. -/

open CategoryTheory Limits HomotopicalAlgebra

namespace HigherToposTheory.Examples.RelativeCellAttachmentDiagram

noncomputable section

private abbrev C := Set Bool
private def middle : C := {false}

private def first : (⊥ : C) ⟶ middle := homOfLE bot_le
private def last : middle ⟶ (⊤ : C) := homOfLE le_top

private def coarse : ComposableArrows C 3 :=
  ComposableArrows.mk₃ first (𝟙 middle) last

private def total := TransfiniteCompositionOfShape.ofComposableArrows coarse

private def generator (j : Fin 4) (_ : Unit) :
    total.F.obj j ⟶ total.F.obj (Order.succ j) :=
  total.F.map (homOfLE (Order.le_succ j))

private def singletonAttachment (j : Fin 4) :
    AttachCells (generator j) (generator j ()) where
  ι := Unit
  π := id
  cofan₁ := Cofan.mk _ (fun _ => 𝟙 _)
  cofan₂ := Cofan.mk _ (fun _ => 𝟙 _)
  isColimit₁ := Cofan.IsColimit.mk _ (fun s => s.inj ())
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  isColimit₂ := Cofan.IsColimit.mk _ (fun s => s.inj ())
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
  m := generator j ()
  hm _ := Subsingleton.elim _ _
  g₁ := 𝟙 _
  g₂ := 𝟙 _
  isPushout := IsPushout.of_id_fst

private def emptyAttachment :
    AttachCells (generator 1) (generator 1 ()) where
  ι := Empty
  π := Empty.elim
  cofan₁ := Cofan.mk (⊥ : C) Empty.elim
  cofan₂ := Cofan.mk (⊥ : C) Empty.elim
  isColimit₁ := Cofan.IsColimit.mk _ (fun _ => homOfLE bot_le)
    (fun _ i => i.elim) (fun _ _ _ => Subsingleton.elim _ _)
  isColimit₂ := Cofan.IsColimit.mk _ (fun _ => homOfLE bot_le)
    (fun _ i => i.elim) (fun _ _ _ => Subsingleton.elim _ _)
  m := 𝟙 _
  g₁ := homOfLE bot_le
  g₂ := homOfLE bot_le
  isPushout := by
    change IsPushout _ (𝟙 _) (𝟙 _) _
    exact IsPushout.of_id_snd

private def complex : RelativeCellComplex generator coarse.hom where
  toTransfiniteCompositionOfShape := total
  attachCells j _ := if h : j = 1 then h.symm ▸ emptyAttachment else singletonAttachment j

private def early : complex.Cells :=
  ⟨0, not_isMax_of_lt (show (0 : Fin 4) < 1 by decide), ()⟩

private def late : complex.Cells :=
  ⟨2, not_isMax_of_lt (show (2 : Fin 4) < 3 by decide), ()⟩

private lemma early_lt_late_stage : early.j < late.j := by decide

private def transition : complex.postCellDiagram.obj early ⟶ complex.postCellDiagram.obj late :=
  complex.postCellDiagram.map (homOfLE (complex.cells_le_of_stage_lt early_lt_late_stage))

/-- The empty middle block contributes no post-cell vertices. -/
example : IsEmpty {a : complex.Cells // a.j = 1} := by
  refine ⟨fun ⟨⟨j, hj, k⟩, h⟩ => ?_⟩
  change j = 1 at h
  subst j
  exact Empty.elim k

/-- The transition across the empty block is a strict inclusion. -/
example : ¬ IsIso transition := by
  intro h
  have hlate : (⊤ : C) ≤ (complex.postCellDiagram.obj late).right :=
    leOfHom (complex.postCellInclusion late)
  have hearly : (complex.postCellDiagram.obj early).right ≤ middle :=
    leOfHom (complex.blockToNext ⟨early.j, early.hj⟩ (complex.postCellCut early))
  have hreverse := leOfHom (inv transition).right
  have ht : true ∈ middle := hearly (hreverse (hlate (Set.mem_univ true)))
  simp [middle] at ht

/-- The first generator reaches the original target along the cross-block
transition and the last vertex's cocone leg. -/
example :
    complex.postCellInclusion early ≫ transition.right ≫ (complex.postCellCocone.ι.app late).right =
      homOfLE (show middle ≤ (⊤ : C) from le_top) := by
  have h := congrArg Under.Hom.right (complex.postCellCocone.w
    (homOfLE (complex.cells_le_of_stage_lt early_lt_late_stage)))
  rw [Under.comp_right] at h
  rw [show transition.right ≫ (complex.postCellCocone.ι.app late).right =
    (complex.postCellCocone.ι.app early).right from h, complex.postCellInclusion_comp_cocone]
  exact Subsingleton.elim _ _

end

end HigherToposTheory.Examples.RelativeCellAttachmentDiagram
