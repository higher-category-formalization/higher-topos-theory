module

import HigherToposTheory.Chapter3.CartesianMappingSimplexOpposite
import Mathlib.CategoryTheory.ComposableArrows.Basic

open CategoryTheory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace CartesianMappingSimplexOppositeExamples

noncomputable section

private def reversedWalkingArrow : (Fin 2)ᵒᵖ ⥤ Fin 2 where
  obj i := i.unop.rev
  map {_ _} f := homOfLE (Fin.rev_le_rev.mpr (leOfHom f.unop))

/-- The printed first diagram value is the point and the last value is the interval. -/
private abbrev diagram : (Fin 2)ᵒᵖ ⥤ SSet.{0} :=
  reversedWalkingArrow ⋙ ComposableArrows.mk₁ (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0}))

private abbrev upperVertex (i : Fin 2) : (cartesianMappingSimplex diagram) _⦋0⦌ :=
  ⟨SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, stdSimplex.obj₀Equiv.symm i⟩

private abbrev intervalUpper : (Δ[1] : SSet.{0}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm (1 : Fin 2)

private abbrev markedEdge : (Δ[1] : SSet.{0}) ⟶ cartesianMappingSimplex diagram :=
  SSet.yonedaEquiv.symm (⟨𝟙 ⦋1⦌, (Δ[1] : SSet.{0}).σ 0 intervalUpper⟩ :
    (cartesianMappingSimplex diagram) _⦋1⦌)

private abbrev unmarkedEdge : (Δ[1] : SSet.{0}) ⟶ cartesianMappingSimplex diagram :=
  SSet.yonedaEquiv.symm (⟨𝟙 ⦋1⦌, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)⟩ :
    (cartesianMappingSimplex diagram) _⦋1⦌)

/-- The distinct interval vertices are retained by the literal last-fiber inclusion. -/
example : upperVertex 0 ≠ upperVertex 1 := by
  intro h
  have hv : stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
      stdSimplex.obj₀Equiv.symm (1 : Fin 2) := eq_of_heq (Sigma.mk.inj_iff.mp h).2
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hv)

/-- A degenerate and a nondegenerate last-fiber edge both lie over the whole base arrow.
The opposite comparison retains precisely the first edge as marked. -/
example :
    markedEdge ≫ cartesianMappingSimplexProjection diagram = 𝟙 _ ∧
    unmarkedEdge ≫ cartesianMappingSimplexProjection diagram = 𝟙 _ ∧
    MarkedSSet.unopEdge (markedEdge ≫ (cartesianMappingSimplexOppositeIso diagram).hom) ∈
      covariantMappingSimplexMarkedEdges (cartesianMappingSimplexCovariantDiagram diagram) ∧
    MarkedSSet.unopEdge (unmarkedEdge ≫ (cartesianMappingSimplexOppositeIso diagram).hom) ∉
      covariantMappingSimplexMarkedEdges (cartesianMappingSimplexCovariantDiagram diagram) := by
  have hproj (x : (Δ[1] : SSet.{0}) _⦋1⦌) :
      SSet.yonedaEquiv.symm (⟨𝟙 ⦋1⦌, x⟩ : (cartesianMappingSimplex diagram) _⦋1⦌) ≫
        cartesianMappingSimplexProjection diagram = 𝟙 _ := by
    let E : ((Δ[1] : SSet.{0}) ⟶ cartesianMappingSimplex diagram) ≃
        (cartesianMappingSimplex diagram) _⦋1⦌ := SSet.yonedaEquiv
    let y : (cartesianMappingSimplex diagram) _⦋1⦌ := ⟨𝟙 ⦋1⦌, x⟩
    change E.symm y ≫ cartesianMappingSimplexProjection diagram = 𝟙 _
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv (E.symm y) = y from E.apply_symm_apply y,
      ← SSet.stdSimplex.map_id, SSet.yonedaEquiv_map]
    rfl
  refine ⟨hproj _, hproj _, ?_, ?_⟩
  · apply (cartesianMappingSimplexOppositeIso_mem_marked_iff diagram _).2
    exact (cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm diagram _ _).2
      ((Δ[1] : SSet.{0}).σ_mem_degenerate 0 intervalUpper)
  · intro h
    have hd := (cartesianMappingSimplexOppositeIso_mem_marked_iff diagram _).1 h
    exact (stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1)
      ((cartesianMappingSimplexMarkedEdges_yonedaEquiv_symm diagram _ _).1 hd)

end

end CartesianMappingSimplexOppositeExamples
