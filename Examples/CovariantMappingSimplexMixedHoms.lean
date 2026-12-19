module

import HigherToposTheory.Chapter3.CovariantMappingSimplexMixedHoms
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Opposite SSet
open HigherToposTheory.CovariantMappingSimplexMixedHoms
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.CovariantMappingSimplexMixedHomExamples

open SimplicialComponents

noncomputable section

private abbrev diagram : Fin 2 ⥤ SSet.{0} := (Functor.const _).obj (Δ[1] : SSet.{0})
private abbrev x : (diagram.obj 0) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y : (tail diagram) _⦋0⦌ :=
  (covariantMappingSimplexZeroIso ((tailCoface 0).toOrderHom.toFunctor ⋙ diagram)).inv.app (op ⦋0⦌)
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2))

-- The input is the lower vertex of the initial edge-fiber, and the target is
-- the upper vertex of the other edge-fiber. The mixed Hom crosses both directions.
example :
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge diagram x)
        ((covariantMappingSimplexMap diagram (tailCoface 0)).app (op ⦋0⦌) y)) := by
  let _ : IsIso (diagram.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
    change IsIso (𝟙 (Δ[1] : SSet.{0}))
    infer_instance
  exact markedInitialEdge_weakEquivalence_walkingArrow diagram x y

example : edgeVertex (markedInitialEdge diagram x) 1 ≠
    (covariantMappingSimplexMap diagram (tailCoface 0)).app (op ⦋0⦌) y := by
  rw [markedInitialEdge_target, y, covariantMappingSimplexZeroIso_inv_app]
  intro h
  have hh := (Sigma.mk.inj_iff.mp h).2
  have h10 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) :=
    eq_of_heq hh
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h10)

private abbrev collapse : (Δ[1] : SSet.{0}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

private abbrev collapseDiagram : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ collapse

private abbrev collapseTarget : (covariantMappingSimplex collapseDiagram) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, stdSimplex.obj₀Equiv.symm (0 : Fin 1)⟩

/-- The first transition identifies two vertices. The theorem applies to the
original edge from the upper vertex of the initial interval to the second fiber. -/
example : ¬ Mono (collapseDiagram.map (homOfLE (Fin.zero_le (1 : Fin 2)))) ∧
    simplicialGeometricWeakEquivalences
      (edgePrecomp (markedInitialEdge collapseDiagram (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
        collapseTarget) := by
  constructor
  · intro h
    change Mono collapse at h
    have hi := (mono_iff_injective _).mp ((NatTrans.mono_iff_mono_app _).mp h (op ⦋0⦌))
    let a : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
    let b : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
    have he : a = b := hi (stdSimplex.obj₀Equiv.injective (Fin.ext (by
      have h₁ := (stdSimplex.obj₀Equiv (collapse.app (op ⦋0⦌) a)).isLt
      have h₂ := (stdSimplex.obj₀Equiv (collapse.app (op ⦋0⦌) b)).isLt
      omega)))
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective he)
  · apply markedInitialEdge_weakEquivalence collapseDiagram
    have h : stdSimplex.obj₀Equiv
        ((covariantMappingSimplexProjection collapseDiagram).app (op ⦋0⦌) collapseTarget) = 1 := by
      change (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))).toOrderHom 0 = 1
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h]
    decide

end

end HigherToposTheory.CovariantMappingSimplexMixedHomExamples
