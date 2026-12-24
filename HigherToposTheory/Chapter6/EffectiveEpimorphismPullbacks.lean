module

public import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.InfinitySubobjects
import all HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange

/-!
# Effective epimorphisms in pullback squares

[HTT Proposition 6.2.3.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=609)
(April 9, 2017, PDF p. 609, printed p. 591).

A square `σ : Δ¹ ⊗ Δ¹ ⟶ C` has the four sides
- `f : x → t`, the side `Δ¹ × {1}`, and `f' : x' → s`, the side `Δ¹ × {0}`;
- `g : s → t`, the side `{1} × Δ¹`, and `g' : x' → x`, the side `{0} × Δ¹`.

When `σ` is a pullback square, `f'` is the base change of `f` along `g`. These are the orientation
conventions of `IsEffectiveEpimorphism.baseChange_of_isPullbackSquare` (HTT Remark 6.2.3.8).

- `homMk_comp_homMk_eq_of_square`: the square commutes in the homotopy category,
  `[g] ∘ [f'] = [f] ∘ [g']`. Both composites are the class of the diagonal of `σ`, through the
  two 2-simplices `(0, 0) → (1, 0) → (1, 1)` and `(0, 0) → (0, 1) → (1, 1)` of `Δ¹ ⊗ Δ¹`.
- `IsEffectiveEpimorphism.of_square`: if `f'` and `g` are effective epimorphisms, so is `f`. The
  square need not be a pullback.
- **HTT Proposition 6.2.3.15**: `isEffectiveEpimorphism_iff_of_isPullbackSquare`. For a pullback
  square whose side `g` is an effective epimorphism, `f` is an effective epimorphism exactly when
  `f'` is. The implication from `f` to `f'` holds for every `g`; it is HTT Remark 6.2.3.8
  (`IsEffectiveEpimorphism.baseChange_of_isPullbackSquare`).

**Route.** As printed. The forward clause is base change (Remark 6.2.3.8). For the converse,
Corollary 6.2.3.12(1) (`isEffectiveEpimorphism_comp`) makes the composite `g ∘ f'` an effective
epimorphism. The square identifies it in the homotopy category with `f ∘ g'`, so Corollary
6.2.3.12(2) (`isEffectiveEpimorphism_of_comp`) gives `f`.

**Hypotheses.** The printed proposition assumes a semitopos. The statements here assume that `C`
is a quasicategory with universal colimits of shape `N(Δ)ᵒᵖ` (`HasUniversalColimitsOfShape`, which
includes pullbacks) in which every `N(Δ)ᵒᵖ`-indexed diagram has a colimit, as in Remark 6.2.3.8 and
Corollary 6.2.3.12. Every semitopos satisfies both. No Čech nerve and no effectiveness of
groupoids is assumed.

The two triangles of `Δ¹ ⊗ Δ¹` and their faces are the private declarations of
`Chapter6/EffectiveEpimorphismBaseChange`, reached through `import all`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

namespace EffectiveEpimorphismPullbacks

/-- The edge `δ₁ τ` of a 2-simplex `τ` with prescribed outer faces `δ₂ τ = e₀₁` and
`δ₀ τ = e₁₂`, with its endpoints read off from those faces. -/
private def longEdge {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌} {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂}
    (τ : X _⦋2⦌) (h₂ : X.δ 2 τ = e₀₁.edge) (h₀ : X.δ 0 τ = e₁₂.edge) : Edge x₀ x₂ :=
  Edge.mk (X.δ 1 τ)
    ((δ_comp_δ_self_apply (i := (1 : Fin 2)) τ).trans ((congrArg (X.δ 1) h₂).trans e₀₁.src_eq))
    ((δ_comp_δ_self_apply (i := (0 : Fin 2)) τ).symm.trans
      ((congrArg (X.δ 0) h₀).trans e₁₂.tgt_eq))

/-- The 2-simplex `τ` exhibits its long edge as a composite of its two outer faces. -/
private theorem homMk_comp_homMk_longEdge {X : SSet.{u}} {x₀ x₁ x₂ : X _⦋0⦌}
    {e₀₁ : Edge x₀ x₁} {e₁₂ : Edge x₁ x₂} (τ : X _⦋2⦌) (h₂ : X.δ 2 τ = e₀₁.edge)
    (h₀ : X.δ 0 τ = e₁₂.edge) : homMk e₀₁ ≫ homMk e₁₂ = homMk (longEdge τ h₂ h₀) :=
  HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk τ h₂ h₀ rfl)

/-- A face of the 2-simplex `τ ≫ σ` of `X`, computed on `Δ²`. -/
private theorem δ_yonedaEquiv {X : SSet.{u}} {τ : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i : Fin 3) {e : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]}
    (he : stdSimplex.δ i ≫ τ = e) {a : X _⦋1⦌} (ha : e ≫ σ = SSet.yonedaEquiv.symm a) :
    X.δ i (SSet.yonedaEquiv (τ ≫ σ)) = a := by
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, he, ha, Equiv.apply_symm_apply]

end EffectiveEpimorphismPullbacks

open EffectiveEpimorphismBaseChange EffectiveEpimorphismPullbacks in
/-- **A square commutes in the homotopy category.** Let `σ : Δ¹ ⊗ Δ¹ ⟶ X` be a square in a
simplicial set with sides `f : x → t` (`Δ¹ × {1}`), `f' : x' → s` (`Δ¹ × {0}`), `g : s → t`
(`{1} × Δ¹`) and `g' : x' → x` (`{0} × Δ¹`). Then `[g] ∘ [f'] = [f] ∘ [g']` in the homotopy
category: both are the class of the diagonal of `σ`. -/
theorem homMk_comp_homMk_eq_of_square {X : SSet.{u}} {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    {x t x' s : X _⦋0⦌} {f : Edge x t} {f' : Edge x' s} {g : Edge s t} {g' : Edge x' x}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hσg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g.edge)
    (hσg' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g'.edge) :
    homMk f' ≫ homMk g = homMk g' ≫ homMk f := by
  have hl₂ := δ_yonedaEquiv σ 2 δ_two_lowerTriangle hσf'
  have hl₀ := δ_yonedaEquiv σ 0 δ_zero_lowerTriangle hσg
  have hu₂ := δ_yonedaEquiv σ 2 δ_two_upperTriangle hσg'
  have hu₀ := δ_yonedaEquiv σ 0 δ_zero_upperTriangle hσf
  rw [homMk_comp_homMk_longEdge _ hl₂ hl₀, homMk_comp_homMk_longEdge _ hu₂ hu₀]
  congr 1
  ext
  simp only [longEdge, Edge.mk_edge]
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
    ← Category.assoc, δ_one_lowerTriangle, δ_one_upperTriangle]

/-- **HTT Proposition 6.2.3.15, converse clause.** Let `C` be a quasicategory with universal
colimits of shape `N(Δ)ᵒᵖ` in which every `N(Δ)ᵒᵖ`-indexed diagram has a colimit, and let `σ` be a
square in `C` with sides `f`, `f'`, `g` and `g'` as in `homMk_comp_homMk_eq_of_square`. If `f'` and
`g` are effective epimorphisms, so is `f`.

The printed statement takes `σ` to be a pullback square; only its commutativity is used. The
composite `g ∘ f'` is an effective epimorphism by HTT Corollary 6.2.3.12(1); it is homotopic to
`f ∘ g'`, so HTT Corollary 6.2.3.12(2) applies to the factor `f`. -/
theorem IsEffectiveEpimorphism.of_square {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    {x t x' s : C _⦋0⦌} {f : Edge x t} {f' : Edge x' s} {g : Edge s t} {g' : Edge x' x}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hσg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g.edge)
    (hσg' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g'.edge)
    (hf' : IsEffectiveEpimorphism f') (hg : IsEffectiveEpimorphism g) :
    IsEffectiveEpimorphism f := by
  have hsq := homMk_comp_homMk_eq_of_square hσf hσf' hσg hσg'
  have hd : IsEffectiveEpimorphism (f'.comp g) :=
    isEffectiveEpimorphism_comp hU hColim (HomotopyCategory.homMk_comp_homMk (f'.compStruct g))
      hf' hg
  refine isEffectiveEpimorphism_of_comp hU hColim (f := g') ?_ hd
  rw [← hsq, HomotopyCategory.homMk_comp_homMk (f'.compStruct g)]

/-- **HTT Proposition 6.2.3.15.** Let `C` be a quasicategory with universal colimits of shape
`N(Δ)ᵒᵖ` in which every `N(Δ)ᵒᵖ`-indexed diagram has a colimit, and let `σ` be a pullback square
in `C` with sides `f : x → t`, its base change `f' : x' → s`, `g : s → t` and `g' : x' → x`, as in
`homMk_comp_homMk_eq_of_square`. If `g` is an effective epimorphism, then `f` is an effective
epimorphism exactly when `f'` is.

The implication from `f` to `f'` does not use `g`: it is HTT Remark 6.2.3.8,
`IsEffectiveEpimorphism.baseChange_of_isPullbackSquare`. The converse is
`IsEffectiveEpimorphism.of_square`. -/
theorem isEffectiveEpimorphism_iff_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape (simplexCategoryNerve.{u}).op C)
    (hColim : ∀ d : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit d c)
    {σ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hσ : IsPullbackSquare σ)
    {x t x' s : C _⦋0⦌} {f : Edge x t} {f' : Edge x' s} {g : Edge s t} {g' : Edge x' x}
    (hσf : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ σ =
      SSet.yonedaEquiv.symm f.edge)
    (hσf' : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ σ =
      SSet.yonedaEquiv.symm f'.edge)
    (hσg : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g.edge)
    (hσg' : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ σ =
      SSet.yonedaEquiv.symm g'.edge)
    (hg : IsEffectiveEpimorphism g) :
    IsEffectiveEpimorphism f ↔ IsEffectiveEpimorphism f' :=
  ⟨fun hf ↦ hf.baseChange_of_isPullbackSquare hU hColim hσ hσf hσf',
    fun hf' ↦ hf'.of_square hU hColim hσf hσf' hσg hσg' hg⟩

end HigherToposTheory
