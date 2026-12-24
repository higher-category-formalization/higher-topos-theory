module

import HigherToposTheory.Chapter6.RepresentableSubobjects
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.RepresentableSubobjects
open scoped Simplicial

namespace RepresentableSubobjectsExamples

noncomputable section

private abbrev C := (Δ[1] : SSet.{0})
private abbrev c : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
private abbrev p := SSet.const (X := Δ[0]) c

private def triangle : simplicialJoin C (Δ[0] : SSet.{0}) ⟶ C :=
  (simplicialJoinStdIso 1 0).hom ≫ stdSimplex.σ (1 : Fin 2)

private theorem triangle_right : simplicialJoinInr C (Δ[0] : SSet.{0}) ≫ triangle = p := by
  rw [triangle, ← Category.assoc, simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.obj₀Equiv.injective
  rfl

private theorem triangle_left : simplicialJoinInl C (Δ[0] : SSet.{0}) ≫ triangle = 𝟙 C := by
  rw [triangle, ← Category.assoc, simplicialJoinStdIso_inl]
  have h : AugmentedSimplexCategory.inl' ⦋1⦌ ⦋0⦌ = SimplexCategory.δ (2 : Fin 3) := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 C
  exact stdSimplex.δ_comp_σ_succ' rfl

private def walk : C ⟶ pointSlice c :=
  (simplicialOvercategoryHomEquiv p C).symm ⟨triangle, triangle_right⟩

private theorem walk_projection : walk ≫ simplicialOvercategoryProjection p = 𝟙 C := by
  rw [simplicialOvercategoryProjection_homEquiv, walk, Equiv.apply_symm_apply]
  exact triangle_left

private def sourceArrow : (pointSlice c) _⦋0⦌ :=
  walk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)

private def targetArrow : (pointSlice c) _⦋0⦌ :=
  walk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)

private def originalEdge : Edge sourceArrow targetArrow :=
  ⟨yonedaEquiv walk, edge_δ_one walk, edge_δ_zero walk⟩

private theorem projected_walk_vertex (i : Fin 2) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌)
      (walk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) = stdSimplex.obj₀Equiv.symm i :=
  congrArg (fun g : C ⟶ C ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) walk_projection

private def chosenSieve : InfinitySieve (pointSlice c) :=
  (InfinitySieve.ofCharMap (𝟙 C)).comap (simplicialOvercategoryProjection p)

private theorem source_mem : chosenSieve.obj (HomotopyCategory.mk sourceArrow) := by
  change stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection p).app (op ⦋0⦌) sourceArrow) = 0
  rw [sourceArrow, projected_walk_vertex, Equiv.apply_symm_apply]

private theorem target_notMem : ¬chosenSieve.obj (HomotopyCategory.mk targetArrow) := by
  change stdSimplex.obj₀Equiv ((simplicialOvercategoryProjection p).app (op ⦋0⦌) targetArrow) ≠ 0
  rw [targetArrow, projected_walk_vertex, Equiv.apply_symm_apply]
  decide

-- Work in ambient universe 2 with the original walk and sieve in universe 0.
example :
    Nonempty ((rightMappingSpace (yonedaSliceVertex.{0,2} c sourceArrow)
      (characteristicApex.{0,2} c chosenSieve)) _⦋0⦌) ∧
    ¬Nonempty ((rightMappingSpace (yonedaSliceVertex.{0,2} c targetArrow)
      (characteristicApex.{0,2} c chosenSieve)) _⦋0⦌) :=
  ⟨(characteristicApex_nonempty_fiber_iff c chosenSieve sourceArrow).2 source_mem,
    fun h ↦ target_notMem ((characteristicApex_nonempty_fiber_iff c chosenSieve targetArrow).1 h)⟩

-- On the nondegenerate edge, the comparison keeps the literal Yoneda action.
example :
    (simplicialOvercategoryProjection (SSet.const (X := Δ[0]) (representable.{0,2} c))).app
        (op ⦋1⦌) (yonedaSliceEdge.{0,2} c originalEdge).edge =
      (PresheafAmbient.yoneda.{0,2} C).app (op ⦋1⦌)
        (ULift.up (ULift.up (yonedaEquiv (𝟙 C)))) := by
  have h := congrArg (fun g ↦ g.app (op ⦋1⦌) (ULift.up (ULift.up originalEdge.edge)))
    (yonedaSliceMap_projection.{0,2} c)
  change _ = (PresheafAmbient.yoneda.{0,2} C).app (op ⦋1⦌)
    (ULift.up (ULift.up ((simplicialOvercategoryProjection p).app (op ⦋1⦌) (yonedaEquiv walk)))) at h
  rw [← SSet.yonedaEquiv_comp, walk_projection] at h
  unfold yonedaSliceEdge
  exact h

end
end RepresentableSubobjectsExamples
