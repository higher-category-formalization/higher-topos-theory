module

import HigherToposTheory

/-! HTT Proposition 6.2.3.15 resolves through the Book root. A public caller combines its converse
clause with Proposition 6.2.3.7(1): if the base change of `f` along an effective epimorphism `g` is
an equivalence, then `f` is an effective epimorphism. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HigherToposTheory
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    {x t x' s : C _⦋0⦌} {f : SSet.Edge x t} {f' : SSet.Edge x' s} {g : SSet.Edge s t}
    {g' : SSet.Edge x' x}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hσg : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g.edge)
    (hσg' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g'.edge)
    (hg : IsEffectiveEpimorphism g) (hf' : IsIso (SSet.HomotopyCategory.homMk f')) :
    IsEffectiveEpimorphism f :=
  (isEffectiveEpimorphism_iff_of_isPullbackSquare hU hColim hσ hσf hσf' hσg hσg' hg).2
    (isEffectiveEpimorphism_of_isIso f' hf')

example : List Lean.Name :=
  [``homMk_comp_homMk_eq_of_square, ``IsEffectiveEpimorphism.of_square,
    ``isEffectiveEpimorphism_iff_of_isPullbackSquare]
