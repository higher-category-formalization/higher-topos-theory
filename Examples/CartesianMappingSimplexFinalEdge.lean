module

import HigherToposTheory.Chapter3.CartesianMappingSimplexFinalEdge
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory HigherToposTheory Opposite SSet
open CartesianMappingSimplexFinalEdge CovariantMappingSimplexMixedHoms
open scoped Simplicial

namespace CartesianMappingSimplexFinalEdgeExamples

noncomputable section

private def reversedWalkingArrow : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map {_ _} f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

private abbrev lower : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev upper : (Δ[1] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

private abbrev collapse : (Δ[2] : SSet.{0}) ⟶ Δ[1] := SSet.const upper

private abbrev diagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} :=
  reversedWalkingArrow ⋙ ComposableArrows.mk₁ collapse

private abbrev y : (diagram.obj (op (1 : Fin 2))) _⦋0⦌ := stdSimplex.obj₀Equiv.symm (2 : Fin 3)
private abbrev x : (cartesianMappingSimplex diagram) _⦋0⦌ := fiberVertex diagram 0 lower

private theorem collapse_app_vertex (a : (Δ[2] : SSet.{0}) _⦋0⦌) :
    collapse.app (op ⦋0⦌) a = upper := by
  change (Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op upper = upper
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext_zero_left _ _ rfl
  rw [h, op_id]
  exact ConcreteCategory.congr_hom ((Δ[1] : SSet.{0}).map_id _) upper

-- The final triangle is collapsed to the upper vertex of the first interval.
-- The Hom comparison starts at the other vertex of that interval.
example : ¬ Mono (finalTransition diagram) ∧
    edgeVertex (markedFinalEdge diagram y) 0 = fiberVertex diagram 0 upper ∧
    edgeVertex (markedFinalEdge diagram y) 1 = fiberVertex diagram 1 y ∧
    x ≠ edgeVertex (markedFinalEdge diagram y) 0 ∧
    simplicialGeometricWeakEquivalences (edgePostcomp (markedFinalEdge diagram y) x) := by
  have h₀ : edgeVertex (markedFinalEdge diagram y) 0 = fiberVertex diagram 0 upper :=
    (markedFinalEdge_source diagram y).trans (congrArg (fiberVertex diagram 0) (collapse_app_vertex y))
  refine ⟨?_, h₀, markedFinalEdge_target diagram y, ?_, ?_⟩
  · intro h
    change Mono collapse at h
    have hi := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app _).1 h (op ⦋0⦌))
    let a : (Δ[2] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    have hxy : a = y := hi ((collapse_app_vertex a).trans (collapse_app_vertex y).symm)
    exact (by decide : (0 : Fin 3) ≠ 2) (stdSimplex.obj₀Equiv.symm.injective hxy)
  · rw [h₀]
    intro h
    have hxy : lower = upper := eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
    exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hxy)
  · apply markedFinalEdge_weakEquivalence
    have h : stdSimplex.obj₀Equiv ((cartesianMappingSimplexProjection diagram).app (op ⦋0⦌) x) = 0 := by
      change (stdSimplex.objEquiv.{0} (stdSimplex.objEquiv.{0}.symm
        (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).toOrderHom 0 = 0
      rw [Equiv.apply_symm_apply]
      rfl
    rw [h]
    decide

end

end CartesianMappingSimplexFinalEdgeExamples
