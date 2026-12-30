module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ProjectedCotensorTriangle
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import HigherToposTheory.Chapter7.ArrowsOverEdge

/-! # The projected composition of the three right-cone faces -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
private theorem projected_rightConeOverEdgeOfCone_comp
    {X : SSet.{u + 1}} [X.Quasicategory] {m : ℕ} {S Y : X _⦋0⦌} {e : Edge S Y}
    (α : Edge.CompStruct (Edge.id S) e e)
    (σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)
    (hσ : σ ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm α.simplex)
    (p : ArrowsOverTriangle α ⟶ ArrowsOver e)
    (hp₀ : ArrowsOverTriangle.ofVertex₀ α ≫ p = ArrowsOver.ofSource e)
    (hp₁ : ArrowsOverTriangle.ofVertex₁ α ≫ p = ArrowsOver.ofSource e)
    (hp₂ : ArrowsOverTriangle.ofVertex₂ α ≫ p = ArrowsOver.ofTarget e)
    (hp₁₂ : ArrowsOverTriangle.ofEdge₁₂ α ≫ p = 𝟙 (ArrowsOver e))
    (hp₀₂ : ArrowsOverTriangle.ofEdge₀₂ α ≫ p = 𝟙 (ArrowsOver e))
    (R : simplicialJoin (Δ[0] : SSet.{u + 1}) (sphereRightCone m) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj X)
    (hR : simplicialJoinInr _ _ ≫ R =
      sphereRightConeProj m ≫ curry ((β_ (Δ[2] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ uncurry σ))
    {b : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hb : stdSimplex.δ (1 : Fin 3) ≫ σ = b) :
    let d₂ := arrowEdgeRightDiagram m (stdSimplex.δ (2 : Fin 3) ≫ σ)
    let d₀ := arrowEdgeRightDiagram m (stdSimplex.δ (0 : Fin 3) ≫ σ)
    let d₁ := arrowEdgeRightDiagram m b
    ∀ (ht₂ : (stdSimplex.δ (2 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm (Edge.id S).edge)
      (ht₀ : (stdSimplex.δ (0 : Fin 3) ≫ σ) ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      (ht₁ : b ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm e.edge)
      (hR₂ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 2) = d₂)
      (hR₀ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 0) = d₀)
      (hR₁ : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X 1) = d₁)
      (hd₂₀ : (d₂ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (hd₂₁ : (d₂ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (hd₀₀ : (d₀ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (hd₀₁ : (d₀ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = Y)
      (hd₁₀ : (d₁ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (sphereRightConeVertex m) = S)
      (hd₁₁ : (d₁ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (sphereRightConeVertex m) = Y),
    have getBoundary (k : Fin 3) {d : sphereRightCone m ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X}
        (h : simplicialJoinInr _ _ ≫ (R ≫ triangleFace X k) = d) (i : Fin 2) :
        simplicialJoinInr _ _ ≫ ((R ≫ triangleFace X k) ≫ arrowEndpoint X i) = d ≫ arrowEndpoint X i := by
      rw [← Category.assoc, h]
    let x₀ := rightConeSliceVertex hd₂₀ (getBoundary 2 hR₂ 0)
    let x₁ := rightConeSliceVertex hd₂₁ (getBoundary 2 hR₂ 1)
    let x₁' := rightConeSliceVertex hd₀₀ (getBoundary 0 hR₀ 0)
    let y₂ := rightConeSliceVertex hd₀₁ (getBoundary 0 hR₀ 1)
    let x₀' := rightConeSliceVertex hd₁₀ (getBoundary 1 hR₁ 0)
    let y₂' := rightConeSliceVertex hd₁₁ (getBoundary 1 hR₁ 1)
    let F := ArrowsOver.ofSource e
    let G := ArrowsOver.ofTarget e
    let J := ArrowsOverTriangle.ofEdge₀₁ α ≫ p
    ∀ (hs₀ : ArrowsOver.ofSource (Edge.id S) ≫ J = F)
      (hs₁ : ArrowsOver.ofTarget (Edge.id S) ≫ J = F)
      (hv₀ : x₀ = x₀') (hv₁ : x₁ = x₁') (hv₂ : y₂ = y₂'),
    let u₂ := homMk (rightConeOverEdgeOfCone ht₂ hR₂ hd₂₀ hd₂₁)
    let u₀ := homMk (rightConeOverEdgeOfCone ht₀ hR₀ hd₀₀ hd₀₁)
    let u₁ := homMk (rightConeOverEdgeOfCone ht₁ hR₁ hd₁₀ hd₁₁)
    let u₂' := castVertexOfMapEq hs₀.symm x₀ ≫ homotopyCategoryMap J u₂ ≫ castVertexOfMapEq hs₁ x₁
    u₂' ≫ castVertex F hv₁ ≫ u₀ = castVertex F hv₀ ≫ u₁ ≫ castVertex G hv₂.symm := by
  subst b
  intro d₂ d₀ d₁ ht₂ ht₀ ht₁ hR₂ hR₀ hR₁ hd₂₀ hd₂₁ hd₀₀ hd₀₁ hd₁₀ hd₁₁ getBoundary
    x₀ x₁ x₁' y₂ x₀' y₂' F G J hs₀ hs₁ hv₀ hv₁ hv₂ u₂ u₀ u₁ u₂'
  have hRaw : ArrowsOverTriangle.map₀₁ α u₂ ≫
      castVertex (ArrowsOverTriangle.ofVertex₁ α) hv₁ ≫ ArrowsOverTriangle.map₁₂ α u₀ =
      castVertex (ArrowsOverTriangle.ofVertex₀ α) hv₀ ≫
        ArrowsOverTriangle.map₀₂ α u₁ ≫ castVertex (ArrowsOverTriangle.ofVertex₂ α) hv₂.symm :=
    rightConeOverEdgeOfCone_comp α σ hσ R hR hd₂₀ hd₂₁ hd₀₁
  exact projected_arrowTriangle_comp α p hp₀ hp₁ hp₂ hp₁₂ hp₀₂
    (x₀ := x₀) (x₁ := x₁) (x₁' := x₁') (x₀' := x₀') (y₂ := y₂) (y₂' := y₂')
    hv₀ hv₁ hv₂ u₂ u₀ u₁ hRaw

end HigherToposTheory.RelativeBandFunctor
