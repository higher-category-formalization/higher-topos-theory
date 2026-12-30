module

import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.DegreeZero
import Mathlib.Order.Fin.Basic

/-!
A literal augmentation at the nonidentity edge `0 ⟶ 1` of the nerve of
the two-element chain. Its underlying diagram is the constant zero diagram
in all degrees.
-/

open CategoryTheory LeanFormalizations.Quasicategories Opposite SSet
open HigherToposTheory HigherToposTheory.CoskeletalHypercoverEffectivity
open scoped Simplicial

noncomputable section

private def chainDiagram : SimplicialObjectIn (nerve (Fin 2)) :=
  SSet.const (nerveVertex (0 : Fin 2))

private def chainEdge : (nerve (Fin 2)).Edge (nerveVertex (0 : Fin 2)) (nerveVertex (1 : Fin 2)) :=
  nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))

example : ∃ V : AugmentedSimplicialObjectIn (nerve (Fin 2)),
    V.forget = chainDiagram ∧ V.app (op ⦋1⦌) augmentationEdge = chainEdge.edge ∧
    V.app (op ⦋1⦌) augmentationEdge ≠ (SSet.Edge.id (nerveVertex (0 : Fin 2))).edge := by
  have hFinal : IsFinal (nerve (Fin 2)) (nerveVertex (1 : Fin 2)) :=
    (isFinal_nerve_iff_nonempty_isTerminal _).2 ⟨Limits.IsTerminal.ofUniqueHom
      (fun i ↦ homOfLE (by omega)) (fun _ _ ↦ Subsingleton.elim _ _)⟩
  have hDegree : SSet.yonedaEquiv (chainDiagram.degree 0) = nerveVertex (0 : Fin 2) := by
    rw [SimplicialObjectIn.yonedaEquiv_degree]
    rfl
  obtain ⟨V, hV, hf⟩ := exists_augmentation_fixed_at_zero chainDiagram hFinal (chainEdge.ofEq hDegree.symm rfl)
  refine ⟨V, hV, hf, ?_⟩
  rw [hf]
  intro h
  have h' := congrArg (fun e : (nerve (Fin 2)) _⦋1⦌ ↦ e.obj 1) h
  change (1 : Fin 2) = 0 at h'
  contradiction
