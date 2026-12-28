module

import HigherToposTheory.Chapter7.ConnectedAffineHypercoverRefinement
import all Examples.ConnectedAffineEtaleBasis

/-! Higher-stage selected-cell lifts on the proper `D(2)` chart of `Spec ℤ`. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectedAffineHypercoverRefinement

open HigherToposTheory.Examples.ConnectedAffineEtaleBasis
open HigherToposTheory.SmallEtaleLimitSite
open HigherToposTheory.SplitHypercoverResolution.ChartRestricted

noncomputable section

private abbrev B : (Site base)ᵒᵖ ⥤ SSet.{0} :=
  (Functor.const (Site base)ᵒᵖ).obj ((SimplicialObject.const (Type 0)).obj Bool)

private abbrev W := resolution (connectedAffine base) B
private abbrev p := toBase (connectedAffine base) B

private def label (n : ℕ) (b : Bool) (U : Site base) : Δ[n] ⟶ B.obj (op U) :=
  SSet.yonedaEquiv.symm b

private theorem liftLabel (U : (connectedAffine base).FullSubcategory) (b : Bool) :
    ∃ l : Δ[1] ⟶ W.obj (op U.obj), l ≫ p.app (op U.obj) = label 1 b U.obj := by
  let h₀ : IsInitial (∂Δ[0] : SSet.{0}) :=
    SSet.boundary_zero.{0} ▸ SSet.Subcomplex.isInitialBot
  obtain ⟨l₀, _, hl₀⟩ := lift_on_chart (connectedAffine base) B U 0
    (h₀.to _) (label 0 b U.obj) (h₀.hom_ext _ _)
  let s : (Δ[1] : SSet.{0}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  let β := (SSet.boundary 1).ι ≫ s ≫ l₀
  have hs : s ≫ label 0 b U.obj = label 1 b U.obj := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    change b = SSet.yonedaEquiv (label 1 b U.obj)
    exact (Equiv.apply_symm_apply _ b).symm
  have hβ : β ≫ p.app (op U.obj) = (SSet.boundary 1).ι ≫ label 1 b U.obj := by
    simp only [β, Category.assoc, hl₀, hs]
  obtain ⟨l, _, hl⟩ := lift_on_chart (connectedAffine base) B U 1 β (label 1 b U.obj) hβ
  exact ⟨l, hl⟩

/-- On a genuine proper source chart of `Spec ℤ`, the degree-one selected cells retain
two different original coefficient labels. -/
theorem movingChartLifts :
    ∃ (U : (connectedAffine base).FullSubcategory) (f : (inclusion base).obj U.obj ⟶ openObject),
      genericPrime ∈ Set.range (f.left ≫ twoOpen.ι) ∧
        primeTwo ∉ Set.range (f.left ≫ twoOpen.ι) ∧
        ∃ l₀ l₁ : Δ[1] ⟶ W.obj (op U.obj),
          l₀ ≫ p.app (op U.obj) = label 1 false U.obj ∧
          l₁ ≫ p.app (op U.obj) = label 1 true U.obj ∧ l₀ ≠ l₁ := by
  obtain ⟨A, f, hA, hgen, htwo⟩ := exists_movingConnectedChart
  let U : (connectedAffine base).FullSubcategory := ⟨(affineInclusion base).obj A, hA⟩
  obtain ⟨l₀, h₀⟩ := liftLabel U false
  obtain ⟨l₁, h₁⟩ := liftLabel U true
  refine ⟨U, f, hgen, htwo, l₀, l₁, h₀, h₁, ?_⟩
  intro h
  have h' := congrArg (· ≫ p.app (op U.obj)) h
  rw [h₀, h₁] at h'
  exact Bool.noConfusion (SSet.yonedaEquiv.symm.injective h')

end

end HigherToposTheory.Examples.ConnectedAffineHypercoverRefinement
