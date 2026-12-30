module

import HigherToposTheory.Chapter7.ToposShape.ActualSliceGraphDiagonalTransport
import all Examples.CofilteredSliceConeComparison
import all HigherToposTheory.Chapter6.ColimitTransformations

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.ActualSliceGraphDiagonalTransport

/-- The graph of the literal point-to-two-point inclusion contracts to its
diagonal by Cartesian edges over that same nonconstant inclusion. -/
theorem exists_actualSliceGraphDiagonalTransport_finiteInclusion :
    let C := spaces.{0}
    let I := (Δ[1] : SSet.{1})
    let E := (ihom I).obj C
    let f : I ⟶ C := SSet.yonedaEquiv.symm Examples.CofilteredSliceConeComparison.finiteInclusion.edge
    let K := f.app _ (stdSimplex.obj₀Equiv.symm 1)
    let P := fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{1}) ⟶ C)
    let i : P ⟶ E := pullback.fst _ _
    let a := arrowEndpoint C 0
    ∃ (d : I ⟶ P) (s : P ⊗ I ⟶ P) (t : I ⟶ (ihom E).obj E) (z : P _⦋0⦌),
      d ≫ i ≫ a = f ∧ SSet.ι₀ ≫ s = 𝟙 P ∧ SSet.ι₁ ≫ s = SSet.const z ∧
      ∀ k : I _⦋0⦌,
        let e := lift (SSet.const (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (𝟙 I) ≫ s ≫ i
        let g := lift e (SSet.const k) ≫ uncurry t
        HigherToposTheory.IsCartesianEdge (targetEval C) g ∧ g ≫ targetEval C = f := by
  intro C I E f K P i a
  let d₀ := curry (intervalMax ≫ f)
  have hd₁ : d₀ ≫ arrowEndpoint C 1 = SSet.const K := by
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 1 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_one_intervalMax, SSet.const_comp]
  let d : I ⟶ P := pullback.lift d₀ (stdSimplex.isTerminalObj₀.from I) (by rw [hd₁, SSet.comp_const])
  have hd₀ : d ≫ i ≫ a = f := by
    rw [← Category.assoc, show d ≫ i = d₀ from pullback.lift_fst _ _ _]
    change curry (intervalMax ≫ f) ≫ arrowEndpoint C 0 = _
    rw [curry_arrowEndpoint, leftCylinderEndpoint, ← Category.assoc,
      ColimitTransformation.lift_const_zero_intervalMax, Category.id_comp]
  obtain ⟨_, _, t, _, _, _, _, _, _, _, ht, _, h₀, h₁⟩ := exists_actualSliceGraphSections.{0}
  obtain ⟨z, s, _, hs₀, hs₁, _, hs⟩ :=
    exists_actualSliceGraphDiagonalTransport K (stdSimplex.δ 2 ≫ t) ht h₀ (h₁ K)
  refine ⟨d, s, stdSimplex.δ 2 ≫ t, z, hd₀, hs₀, hs₁, ?_⟩
  intro k
  obtain ⟨hCart, hBase⟩ := hs (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) k
  refine ⟨hCart, hBase.trans ?_⟩
  have hdVertex : i.app (op ⦋0⦌) (d.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      SSet.yonedaEquiv (curry (fst I (Δ[0] : SSet.{1}) ≫ f)) := by
    have hMap : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{1}) ⟶ I) ≫ d ≫ i =
        curry (fst I (Δ[0] : SSet.{1}) ≫ f) := by
      rw [show d ≫ i = d₀ from pullback.lift_fst _ _ _, ← curry_natural_left]
      change curry ((I ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMax ≫ f) = _
      congr 1
      have hMax : (I ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) :
          I ⊗ (Δ[0] : SSet.{1}) ⟶ I ⊗ I) ≫ intervalMax = fst I Δ[0] := by
        have hCore : (I ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) :
            I ⊗ (Δ[0] : SSet.{1}) ⟶ I ⊗ I) =
              fst I Δ[0] ≫ lift (𝟙 I) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
          apply CartesianMonoidalCategory.hom_ext
          · rw [whiskerLeft_fst, Category.assoc, lift_fst, Category.comp_id]
          · rw [whiskerLeft_snd, Category.assoc, lift_snd, SSet.comp_const, SSet.comp_const]
        rw [hCore, Category.assoc, ColimitTransformation.lift_intervalMax_const_zero, Category.comp_id]
      rw [← Category.assoc, hMax]
    rw [← hMap, ← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  rw [hdVertex, arrowVertexEquiv_yonedaEquiv_curry, lift_fst_assoc, Category.id_comp]

end Examples.ActualSliceGraphDiagonalTransport
