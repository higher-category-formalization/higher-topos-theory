module

import HigherToposTheory.Chapter6.GeneratedSieveImage
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.RepresentableSubobjects HigherToposTheory.GeneratedSieveImage
open scoped Simplicial

namespace GeneratedSieveImageExamples

noncomputable section

private abbrev C := (Δ[2] : SSet.{0})
private abbrev c : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
private abbrev p := SSet.const (X := Δ[0]) c

private def walk : C ⟶ pointSlice c :=
  (simplicialOvercategoryHomEquiv p C).symm
    ⟨(simplicialJoinStdIso 2 0).hom ≫ stdSimplex.σ (2 : Fin 3), by
      rw [← Category.assoc, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      rfl⟩

private theorem walk_projection : walk ≫ simplicialOvercategoryProjection p = 𝟙 C := by
  rw [simplicialOvercategoryProjection_homEquiv, walk, Equiv.apply_symm_apply,
    ← Category.assoc, simplicialJoinStdIso_inl]
  have h : AugmentedSimplexCategory.inl' ⦋2⦌ ⦋0⦌ = SimplexCategory.δ (3 : Fin 4) := by
    ext i
    fin_cases i <;> rfl
  rw [h]
  change stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) = 𝟙 C
  exact stdSimplex.δ_comp_σ_succ' rfl

private abbrev arrow (i : Fin 3) : (pointSlice c) _⦋0⦌ :=
  walk.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)

private def moving : Edge (arrow 0) (arrow 1) := by
  let e := stdSimplex.δ (2 : Fin 3) ≫ walk
  exact ⟨SSet.yonedaEquiv e, edge_δ_one e, edge_δ_zero e⟩

private theorem projected_arrow (i : Fin 3) :
    (simplicialOvercategoryProjection p).app (op ⦋0⦌) (arrow i) = stdSimplex.obj₀Equiv.symm i :=
  congrArg (fun g : C ⟶ C ↦ g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) walk_projection

-- Displayed in universe 3, this index type is small in universe 0. The
-- presheaf ambient is in universe 2 and the original arrows are in universe 0.
private abbrev family : ULift.{3} (Fin 1) → (pointSlice c) _⦋0⦌ := fun _ ↦ arrow 1

private abbrev S := generated family

private theorem moving_mem : S.obj (HomotopyCategory.mk (arrow 0)) :=
  S.closed (HomotopyCategory.homMk moving) (generator_mem family (ULift.up 0))

private theorem last_notMem : ¬ S.obj (HomotopyCategory.mk (arrow 2)) := by
  let T := (InfinitySieve.ofCharMap (stdSimplex.σ (0 : Fin 2))).comap
    (simplicialOvercategoryProjection p)
  have hT : S ≤ T := (generated_le_iff family T).2 (by
    intro α
    change stdSimplex.obj₀Equiv ((stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection p).app (op ⦋0⦌) (arrow 1))) = 0
    rw [projected_arrow]
    rfl)
  intro h
  have hh := hT _ h
  change stdSimplex.obj₀Equiv ((stdSimplex.σ (0 : Fin 2)).app (op ⦋0⦌)
    ((simplicialOvercategoryProjection p).app (op ⦋0⦌) (arrow 2))) = 0 at hh
  rw [projected_arrow] at hh
  exact (show (1 : Fin 2) ≠ 0 by decide) hh

example :
    Nonempty ((rightMappingSpace (yonedaSliceVertex.{0,2} c (arrow 0))
      (overcategoryVertex (characteristicMono.{0,2} family))) _⦋0⦌) ∧
    ¬Nonempty ((rightMappingSpace (yonedaSliceVertex.{0,2} c (arrow 2))
      (overcategoryVertex (characteristicMono.{0,2} family))) _⦋0⦌) := by
  rw [overcategoryVertex_sliceArrow, characteristicApex_nonempty_fiber_iff,
    characteristicApex_nonempty_fiber_iff]
  exact ⟨moving_mem, last_notMem⟩

-- The coproduct of the empty family maps even to the empty characteristic
-- subobject, although no original arrow belongs to its support.
private abbrev emptyFamily : PEmpty.{4} → (pointSlice c) _⦋0⦌ := PEmpty.elim

example :
    Nonempty ((rightMappingSpace (coproductCone.{0,2} emptyFamily).apex
      (overcategoryVertex (characteristicMono.{0,2} emptyFamily))) _⦋0⦌) ∧
    ∀ a : (pointSlice c) _⦋0⦌, ¬Nonempty ((rightMappingSpace (yonedaSliceVertex.{0,2} c a)
      (overcategoryVertex (characteristicMono.{0,2} emptyFamily))) _⦋0⦌) := by
  rw [overcategoryVertex_sliceArrow]
  refine ⟨(CoproductCone.nonempty_mapping_iff (coproductCone emptyFamily)).2
    ((generated_le_iff emptyFamily _).2 (fun i ↦ i.elim)), ?_⟩
  intro a ha
  have h : generated emptyFamily ≤ (⊥ : InfinitySieve (pointSlice c)) :=
    (generated_le_iff emptyFamily _).2 (fun i ↦ i.elim)
  exact InfinitySieve.bot_obj _ (h _ ((characteristicApex_nonempty_fiber_iff c _ a).1 ha))

end
end GeneratedSieveImageExamples
