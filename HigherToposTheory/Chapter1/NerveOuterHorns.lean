module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
public import Mathlib.CategoryTheory.Groupoid

/-!
# The outer two-horn test for ordinary nerves

HTT Remark 1.1.2.3 interprets a filler in the nerve of an ordinary category
for the outer horn missing face two as a factorization of one of the two
supplied arrows through the other. Existence for all such horns is
equivalent to the category being a groupoid.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace HigherToposTheory

private theorem nerve_mk₁_injective {C : Type u} [Category.{v} C] {x y : C}
    {f g : x ⟶ y} (h : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g) : f = g := by
  rw [← Arrow.mk_inj]
  exact congrArg ComposableArrows.arrowEquiv h

private noncomputable def nerveCospanHorn {C : Type u} [Category.{v} C] {a b c : C}
    (f : a ⟶ c) (g : b ⟶ c) : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C :=
  SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (SSet.yonedaEquiv.symm (nerve.edgeMk g).edge)
    ((SSet.Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk f)).trans
      (SSet.Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk g)).symm)

private theorem factor_of_nerveCospanHorn_filler {C : Type u} [Category.{v} C] {a b c : C}
    {f : a ⟶ c} {g : b ⟶ c} {simplex : (Δ[2] : SSet.{max u v}) ⟶ nerve C}
    (hsimplex : Λ[2, 2].ι ≫ simplex = nerveCospanHorn f g) :
    ∃ h : a ⟶ b, h ≫ g = f := by
  have h₀ : SSet.stdSimplex.δ 0 ≫ simplex = SSet.yonedaEquiv.symm (nerve.edgeMk g).edge := by
    calc
      _ = SSet.horn₂₂.ι₁₂ ≫ (Λ[2, 2].ι ≫ simplex) := by simp
      _ = SSet.yonedaEquiv.symm (nerve.edgeMk g).edge := by
        rw [hsimplex, nerveCospanHorn, IsPushout.inr_desc]
  have h₁ : SSet.stdSimplex.δ 1 ≫ simplex = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
    calc
      _ = SSet.horn₂₂.ι₀₂ ≫ (Λ[2, 2].ι ≫ simplex) := by simp
      _ = SSet.yonedaEquiv.symm (nerve.edgeMk f).edge := by
        rw [hsimplex, nerveCospanHorn, IsPushout.inl_desc]
  have d₀ := congrArg SSet.yonedaEquiv h₀
  have d₁ := congrArg SSet.yonedaEquiv h₁
  simp only [SSet.stdSimplex.yonedaEquiv_δ_comp, nerve.edgeMk_edge] at d₀ d₁
  obtain ⟨a', b', c', f', g', hs⟩ :=
    ComposableArrows.mk₂_surjective (SSet.yonedaEquiv simplex)
  rw [hs, nerve.δ₀_mk₂_eq] at d₀
  rw [hs, nerve.δ₁_mk₂_eq] at d₁
  have ha : a' = a := congrArg ComposableArrows.left d₁
  have hb : b' = b := congrArg ComposableArrows.left d₀
  have hc : c' = c := congrArg ComposableArrows.right d₀
  subst a' b' c'
  have hg : g' = g := nerve_mk₁_injective d₀
  exact ⟨f', hg ▸ nerve_mk₁_injective d₁⟩

/-- The outer horn Λ[2, 2] in an ordinary nerve specifies a pair of arrows
with common target. Filling every such horn is equivalent to finding a
factorization for every pair. -/
theorem nerve_outerTwoHornFilling_iff_triangle (C : Type u) [Category.{v} C] :
    (∀ f : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C,
      ∃ g : Δ[2] ⟶ nerve C, Λ[2, 2].ι ≫ g = f) ↔
    ∀ {a b c : C} (f : a ⟶ c) (g : b ⟶ c), ∃ h : a ⟶ b, h ≫ g = f := by
  constructor
  · intro fills a b c f g
    obtain ⟨_, hs⟩ := fills (nerveCospanHorn f g)
    exact factor_of_nerveCospanHorn_filler hs
  · intro factor horn
    obtain ⟨a, c, f, hf⟩ :=
      ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (SSet.horn₂₂.ι₀₂ ≫ horn))
    obtain ⟨b, c', g, hg⟩ :=
      ComposableArrows.mk₁_surjective (SSet.yonedaEquiv (SSet.horn₂₂.ι₁₂ ≫ horn))
    have targetEqual := congrArg (fun k ↦ SSet.yonedaEquiv (k ≫ horn))
      (SSet.horn₂₂.isPushout.w (C := SSet.{max u v}))
    rw [Category.assoc, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp,
      SSet.stdSimplex.yonedaEquiv_δ_comp, hf, hg] at targetEqual
    have hc : c = c' := congrArg CategoryTheory.nerveEquiv targetEqual
    subst c'
    obtain ⟨h, hh⟩ := factor f g
    let chain : (nerve C) _⦋2⦌ := ComposableArrows.mk₂ h g
    have yoneda_chain : SSet.yonedaEquiv (SSet.yonedaEquiv.symm chain) = chain :=
      Equiv.apply_symm_apply _ _
    refine ⟨SSet.yonedaEquiv.symm chain, ?_⟩
    apply SSet.horn₂₂.isPushout.hom_ext
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, yoneda_chain]
      exact (nerve.δ₁_mk₂_eq h g).trans (congrArg ComposableArrows.mk₁ hh |>.trans hf.symm)
    · apply SSet.yonedaEquiv.injective
      rw [← Category.assoc, SSet.horn.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp, yoneda_chain]
      exact (nerve.δ₀_mk₂_eq h g).trans hg.symm

/-- A category has all fillers for the outer horn Λ[2, 2] in its nerve
if and only if every morphism of the category is invertible. -/
theorem nerve_outerTwoHornFilling_iff_isGroupoid (C : Type u) [Category.{v} C] :
    (∀ f : (Λ[2, 2] : SSet.{max u v}) ⟶ nerve C,
      ∃ g : Δ[2] ⟶ nerve C, Λ[2, 2].ι ≫ g = f) ↔ IsGroupoid C := by
  rw [nerve_outerTwoHornFilling_iff_triangle]
  constructor
  · intro factor
    constructor
    intro x y f
    obtain ⟨g, hg⟩ := factor (𝟙 y) f
    obtain ⟨h, hh⟩ := factor (𝟙 x) g
    have hf : f = h := by
      calc
        f = (h ≫ g) ≫ f := by rw [hh, Category.id_comp]
        _ = h := by rw [Category.assoc, hg, Category.comp_id]
    exact ⟨⟨g, hf.symm ▸ hh, hg⟩⟩
  · intro h a b c f g
    exact ⟨f ≫ inv g, by simp⟩

-- The walking arrow has a horn with edges id₁ and 0 ⟶ 1. A filler
-- would contain an edge 1 ⟶ 0.
example : ¬ ∃ simplex : (Δ[2] : SSet.{0}) ⟶ nerve (Fin 2),
    Λ[2, 2].ι ≫ simplex = nerveCospanHorn (𝟙 (1 : Fin 2))
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) := by
  rintro ⟨_, hs⟩
  obtain ⟨h, _⟩ := factor_of_nerveCospanHorn_filler hs
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h)

end HigherToposTheory
