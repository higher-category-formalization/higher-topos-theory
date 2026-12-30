module

import HigherToposTheory.Chapter5.SaturatedOrdinaryNerveWeakSaturation

/-!
An ordinary square whose source and target both move in the three-element chain,
and a chain whose final stage is strictly above its prefix colimit.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.SaturatedOrdinaryNerveExample

private def first : (0 : Fin 3) ⟶ 1 := homOfLE (by decide)

private def second : (1 : Fin 3) ⟶ 2 := homOfLE (by decide)

private def shift : Arrow.mk first ⟶ Arrow.mk second :=
  Arrow.homMk first second (Subsingleton.elim _ _)

private noncomputable def shiftEdge :=
  nerveEdge shift ≫ ordinaryArrowNerveComparison (Fin 3)

example :
    shiftEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = arrowVertex (nerveEdge first) ∧
      shiftEdge.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        arrowVertex (nerveEdge second) := by
  constructor
  · change (ordinaryArrowNerveComparison (Fin 3)).app (op ⦋0⦌)
        (nerveVertex (Arrow.mk first)) = _
    exact ordinaryArrowNerveComparison_vertex first
  · change (ordinaryArrowNerveComparison (Fin 3)).app (op ⦋0⦌)
        (nerveVertex (Arrow.mk second)) = _
    exact ordinaryArrowNerveComparison_vertex second

example : arrowVertex (nerveEdge first) ≠ arrowVertex (nerveEdge second) := by
  intro h
  have he := congrArg edgeOfArrowVertex h
  rw [edgeOfArrowVertex_arrowVertex, edgeOfArrowVertex_arrowVertex] at he
  have hs := congrArg (fun e : (Δ[1] : SSet) ⟶ nerve (Fin 3) ↦
    (SSet.yonedaEquiv e).obj 0) he
  change (0 : Fin 3) = 1 at hs
  exact (by decide : (0 : Fin 3) ≠ 1) hs

private def start : Under (0 : Fin 3) := Under.mk first

private def finish : Under (0 : Fin 3) := Under.mk (first ≫ second)

private def jump : start ⟶ finish := Under.homMk second rfl

private noncomputable def stage : WithTop ℕ →o Fin 2 where
  toFun j := if j = ⊤ then 1 else 0
  monotone' i j h := by
    by_cases hi : i = ⊤
    · have hj : j = ⊤ := top_unique (hi ▸ h)
      simp [hi, hj]
    · by_cases hj : j = ⊤ <;> simp [hi, hj]

private noncomputable def chain : WithTop ℕ ⥤ Under (0 : Fin 3) :=
  stage.monotone.functor ⋙ ComposableArrows.mk₁ jump

private theorem chain_obj_finite (j : Set.Iio (⊤ : WithTop ℕ)) :
    (earlierStages chain ⊤).obj j = start := by
  have hj : j.val < (⊤ : WithTop ℕ) := j.2
  change (ComposableArrows.mk₁ jump).obj (if j.val = ⊤ then 1 else 0) = start
  simp [hj.ne]

private theorem chain_obj_top : chain.obj ⊤ = finish := by
  change (ComposableArrows.mk₁ jump).obj (if (⊤ : WithTop ℕ) = ⊤ then 1 else 0) = finish
  simp

private noncomputable def prefixCocone : Cocone (earlierStages chain ⊤) where
  pt := start
  ι.app j := eqToHom (chain_obj_finite j)
  ι.naturality _ _ _ := Under.UnderMorphism.ext (Subsingleton.elim _ _)

private noncomputable def prefixColimit : IsColimit prefixCocone where
  desc t := (eqToHom (chain_obj_finite ⟨0, WithTop.coe_lt_top 0⟩).symm) ≫
    t.ι.app ⟨0, WithTop.coe_lt_top 0⟩
  fac _ _ := Under.UnderMorphism.ext (Subsingleton.elim _ _)
  uniq _ _ _ := Under.UnderMorphism.ext (Subsingleton.elim _ _)

private noncomputable def prefixComparison : start ⟶ finish :=
  prefixColimit.desc ((Set.principalSegIio (⊤ : WithTop ℕ)).cocone chain) ≫ eqToHom chain_obj_top

example : IsColimitDiagram (ordinaryUnderArrowNerveCone prefixCocone) := by
  let : Nonempty (Set.Iio (⊤ : WithTop ℕ)) := ⟨⟨0, WithTop.coe_lt_top 0⟩⟩
  exact isColimitDiagram_ordinaryUnderArrowNerveCone prefixCocone prefixColimit

example :
    Order.IsSuccLimit (⊤ : WithTop ℕ) ∧ prefixComparison.right = second ∧
      ¬ IsIso prefixComparison.right := by
  refine ⟨by simp [WithTop.isSuccLimit_iff], Subsingleton.elim _ _, ?_⟩
  intro h
  have hle : (2 : Fin 3) ≤ 1 := leOfHom (@inv (Fin 3) _ _ _ prefixComparison.right h)
  exact (by decide : ¬ (2 : Fin 3) ≤ 1) hle

end HigherToposTheory.SaturatedOrdinaryNerveExample
