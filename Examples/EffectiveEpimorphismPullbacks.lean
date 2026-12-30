module

import all Examples.ColimitTransformations
import all Examples.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter1.DegenerateEdgeMaps
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks

/-! Witnesses for HTT Proposition 6.2.3.15.

- In any quasicategory with the hypotheses of Proposition 6.2.3.15, an effective epimorphism
  `g : s → t` is the side `{1} × Δ¹` of the pullback square `(i, j) ↦ g(j)`, whose sides
  `Δ¹ × {1}` and `Δ¹ × {0}` are the identities of `t` and `s`. All hypotheses of the proposition
  hold for this square, and the converse clause recovers the identity of `t` from the identity of
  `s` and `g`. The square is a pullback by the private `isPullbackSquare_snd_comp` of
  `Examples/EffectiveEpimorphismBaseChange`, reached through `import all`.
- The terminal quasicategory meets the hypotheses (the private helpers
  `hasUniversalColimitsOfShape_point` and `exists_isInfinityColimit_point` of
  `Examples/ColimitTransformations`), and every square in it is a pullback square whose four
  sides are identities.
- The square commutes in the homotopy category of `Δ¹ ⊗ Δ¹` itself: for the identity square the
  four sides are the edges of `Δ¹ ⊗ Δ¹`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

noncomputable section

/-- The vertex `0` of `Δ¹` goes to the source of an edge. -/
private theorem app_obj₀Equiv_symm_zero {C : SSet.{u}} {s t : C _⦋0⦌} (g : SSet.Edge s t) :
    (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = s := by
  have h : (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.yonedaEquiv (stdSimplex.δ 1) := by
    apply stdSimplex.ext; intro j; fin_cases j; with_unfolding_all rfl
  rw [h, ← SSet.yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    g.src_eq]

/-- The vertex `1` of `Δ¹` goes to the target of an edge. -/
private theorem app_obj₀Equiv_symm_one {C : SSet.{u}} {s t : C _⦋0⦌} (g : SSet.Edge s t) :
    (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = t := by
  have h : (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) =
      SSet.yonedaEquiv (stdSimplex.δ 0) := by
    apply stdSimplex.ext; intro j; fin_cases j; with_unfolding_all rfl
  rw [h, ← SSet.yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
    g.tgt_eq]

/-- **An effective epimorphism as the side `g` of a pullback square.** Let `g : s → t` be an
effective epimorphism of a quasicategory with the hypotheses of HTT Proposition 6.2.3.15. In the
pullback square `(i, j) ↦ g(j)` the side `f` is the identity of `t`, its base change `f'` is the
identity of `s`, and both vertical sides are `g`. The proposition then says that `id_t` is an
effective epimorphism exactly when `id_s` is, and its converse clause derives `id_t` from `id_s`
and `g`. -/
example {C : SSet.{0}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{0}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{0}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {s t : C _⦋0⦌} (g : SSet.Edge s t) (hg : IsEffectiveEpimorphism g) :
    (IsEffectiveEpimorphism (SSet.Edge.id t) ↔ IsEffectiveEpimorphism (SSet.Edge.id s)) ∧
      IsEffectiveEpimorphism (SSet.Edge.id t) := by
  have hhoriz (i : Fin 2) {v : C _⦋0⦌}
      (hv : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = v) :
      lift (𝟙 (Δ[1] : SSet.{0})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          snd (Δ[1] : SSet.{0}) Δ[1] ≫ SSet.yonedaEquiv.symm g.edge =
        SSet.yonedaEquiv.symm (SSet.Edge.id v).edge := by
    rw [lift_snd_assoc, SSet.const_comp, hv, yonedaEquiv_symm_id_edge]
  have hvert (i : Fin 2) :
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{0})) ≫
          snd (Δ[1] : SSet.{0}) Δ[1] ≫ SSet.yonedaEquiv.symm g.edge =
        SSet.yonedaEquiv.symm g.edge := by
    rw [lift_snd_assoc, Category.id_comp]
  have hσf := hhoriz 1 (app_obj₀Equiv_symm_one g)
  have hσf' := hhoriz 0 (app_obj₀Equiv_symm_zero g)
  refine ⟨isEffectiveEpimorphism_iff_of_isPullbackSquare hU hColim (isPullbackSquare_snd_comp _)
    hσf hσf' (hvert 1) (hvert 0) hg, ?_⟩
  exact (isEffectiveEpimorphism_id s).of_square hU hColim hσf hσf' (hvert 1) (hvert 0) hg

/-- **The terminal quasicategory meets the hypotheses of HTT Proposition 6.2.3.15.** Every square
`σ` in `Δ⁰` is a pullback square with four identity sides, and the converse clause of the
proposition applies to it. -/
example (σ : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ Δ[0]) :
    let v := σ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
    IsEffectiveEpimorphism (SSet.Edge.id v) := by
  intro v
  have : (Δ[0] : SSet.{0}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2
      ⟨innerFibrations.of_isIso _⟩
  have hσ : σ = snd _ _ ≫ (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hside (a : (Δ[1] : SSet.{0}) ⟶ Δ[1] ⊗ Δ[1]) :
      a ≫ σ = SSet.yonedaEquiv.symm (SSet.Edge.id v).edge :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  exact (isEffectiveEpimorphism_iff_of_isPullbackSquare (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (hσ ▸ isPullbackSquare_snd_comp _) (hside _) (hside _)
    (hside _) (hside _) (isEffectiveEpimorphism_id v)).2 (isEffectiveEpimorphism_id v)

/-- The vertex `(i, j)` of `Δ¹ ⊗ Δ¹`. -/
private abbrev sqVertex (i j : Fin 2) : ((Δ[1] : SSet.{0}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- Compute a vertex of `Δ¹ ⊗ Δ¹` coordinatewise. -/
local macro "sqVertex_tac" : tactic =>
  `(tactic| (apply Prod.ext <;>
    (apply stdSimplex.ext; intro j; fin_cases j; with_unfolding_all rfl)))

/-- **The square `Δ¹ ⊗ Δ¹` commutes in its homotopy category.** Going right along `Δ¹ × {0}` and
then up along `{1} × Δ¹` agrees with going up along `{0} × Δ¹` and then right along `Δ¹ × {1}`. -/
example : ∃ (f : SSet.Edge (sqVertex 0 1) (sqVertex 1 1))
    (f' : SSet.Edge (sqVertex 0 0) (sqVertex 1 0)) (g : SSet.Edge (sqVertex 1 0) (sqVertex 1 1))
    (g' : SSet.Edge (sqVertex 0 0) (sqVertex 0 1)),
    SSet.yonedaEquiv.symm f.edge = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ∧
    SSet.yonedaEquiv.symm f'.edge = lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ∧
    SSet.yonedaEquiv.symm g.edge = lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ∧
    SSet.yonedaEquiv.symm g'.edge = lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ∧
    SSet.HomotopyCategory.homMk f' ≫ SSet.HomotopyCategory.homMk g =
      SSet.HomotopyCategory.homMk g' ≫ SSet.HomotopyCategory.homMk f := by
  let f : SSet.Edge (sqVertex 0 1) (sqVertex 1 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1))))
      (by sqVertex_tac) (by sqVertex_tac)
  let f' : SSet.Edge (sqVertex 0 0) (sqVertex 1 0) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0))))
      (by sqVertex_tac) (by sqVertex_tac)
  let g : SSet.Edge (sqVertex 1 0) (sqVertex 1 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _)))
      (by sqVertex_tac) (by sqVertex_tac)
  let g' : SSet.Edge (sqVertex 0 0) (sqVertex 0 1) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _)))
      (by sqVertex_tac) (by sqVertex_tac)
  have hf : SSet.yonedaEquiv.symm f.edge = _ := Equiv.symm_apply_apply _ _
  have hf' : SSet.yonedaEquiv.symm f'.edge = _ := Equiv.symm_apply_apply _ _
  have hg : SSet.yonedaEquiv.symm g.edge = _ := Equiv.symm_apply_apply _ _
  have hg' : SSet.yonedaEquiv.symm g'.edge = _ := Equiv.symm_apply_apply _ _
  refine ⟨f, f', g, g', hf, hf', hg, hg', ?_⟩
  exact homMk_comp_homMk_eq_of_square (σ := 𝟙 _) (by rw [Category.comp_id, hf])
    (by rw [Category.comp_id, hf']) (by rw [Category.comp_id, hg]) (by rw [Category.comp_id, hg'])

end

end HigherToposTheory.Examples
