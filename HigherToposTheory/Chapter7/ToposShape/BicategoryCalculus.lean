module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Comparison of the monads of adjunctions

Let `lX ⊣ rX` and `lY ⊣ rY` be adjunctions in a bicategory, between `S` and `X` and between `S` and
`Y`. A 1-cell `h : X ⟶ Y` and an isomorphism `lX ≫ h ≅ lY` induce a 2-cell
`comparison : lX ≫ rX ⟶ lY ≫ rY`. It is the unique 2-cell which is compatible with the actions of
`lX ≫ rX` and `lY ≫ rY` on `lY` (`eq_comparison_iff`).

* `comparison_id`, `comparison_comp`: compatibility with identities and composition.
* `comparison_congr`: dependence on `h`.
* `comparison_comp_adjunction`: let `h` have a right adjoint `h'` and let `lY ⊣ rY` be the composite
  adjunction. Then the comparison is the unit `𝟙 ⟶ h ≫ h'`, whiskered with `lX` and `rX`.
* `subsingleton_adjunction`: if `𝟙 l` is the only endomorphism of `l`, then there is at most one
  adjunction `l ⊣ r`.
* `exists_adjunction_of_bijective`: a 2-cell `𝟙 ⟶ l ≫ r` is the unit of an adjunction if
  transposition along it is bijective.

These statements are applied to the shape of an ∞-topos, with `S` the ∞-category of spaces.
-/

public section

open CategoryTheory Bicategory

universe w v u

namespace HigherToposTheory.ToposShape

variable {B : Type u} [Bicategory.{w, v} B]

section Adjunction

variable {a b : B} (l : a ⟶ b) (r : b ⟶ a) (η : 𝟙 a ⟶ l ≫ r)

/-- The transpose of `α : k ≫ l ⟶ m` defined by a unit `η`. -/
@[expose] def transpose {c : B} (k : c ⟶ a) (m : c ⟶ b) (α : k ≫ l ⟶ m) : k ⟶ m ≫ r :=
  (ρ_ k).inv ≫ k ◁ η ≫ (α_ k l r).inv ≫ α ▷ r

/-- A 2-cell `η : 𝟙 ⟶ l ≫ r` for which transposition is bijective is the unit of an adjunction. -/
theorem exists_adjunction_of_bijective
    (h : ∀ {c : B} (k : c ⟶ a) (m : c ⟶ b), Function.Bijective (transpose l r η k m)) :
    ∃ adj : l ⊣ r, adj.unit = η := by
  obtain ⟨ε, hε⟩ := (h r (𝟙 b)).2 (λ_ r).inv
  have hr : rightZigzag η ε = (ρ_ r).hom ≫ (λ_ r).inv := by
    rw [← hε, transpose]
    bicategory
  have hl : leftZigzag η ε = (λ_ l).hom ≫ (ρ_ l).inv := by
    apply (h (𝟙 a) (l ≫ 𝟙 b)).1
    calc
      transpose l r η (𝟙 a) (l ≫ 𝟙 b) (leftZigzag η ε) =
          𝟙 _ ⊗≫ (𝟙 a ◁ η ≫ η ▷ (l ≫ r)) ⊗≫ l ◁ ε ▷ r ⊗≫ 𝟙 _ := by
        rw [transpose]; bicategory
      _ = η ⊗≫ l ◁ rightZigzag η ε ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; bicategory
      _ = transpose l r η (𝟙 a) (l ≫ 𝟙 b) ((λ_ l).hom ≫ (ρ_ l).inv) := by
        rw [hr, transpose]; bicategory
  exact ⟨⟨η, ε, hl, hr⟩, rfl⟩

/-- If `l` has at most one endomorphism, then there is at most one adjunction between `l` and
`r`. -/
theorem subsingleton_adjunction {l : a ⟶ b} {r : b ⟶ a} [Subsingleton (l ⟶ l)] :
    Subsingleton (l ⊣ r) := by
  refine ⟨fun adj₁ adj₂ ↦ ?_⟩
  have h₁ : Subsingleton (𝟙 a ≫ l ⟶ l) := ((λ_ l).homFromEquiv (Z := l)).subsingleton
  have h₂ : Subsingleton (𝟙 a ⟶ l ≫ r) := adj₁.homEquiv₂.symm.subsingleton
  have h₃ : Subsingleton (r ⟶ r) := (Bicategory.conjugateEquiv adj₁ adj₁).symm.subsingleton
  have h₄ : Subsingleton (r ⟶ 𝟙 b ≫ r) := ((λ_ r).homToEquiv (Z := r)).subsingleton
  have h₅ : Subsingleton (r ≫ l ⟶ 𝟙 b) := adj₁.homEquiv₂.subsingleton
  cases adj₁
  cases adj₂
  congr
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _

end Adjunction

section Comparison

variable {S X Y Z : B} {lX : S ⟶ X} {rX : X ⟶ S} (adjX : lX ⊣ rX)
  {lY : S ⟶ Y} {rY : Y ⟶ S} (adjY : lY ⊣ rY) {lZ : S ⟶ Z} {rZ : Z ⟶ S} (adjZ : lZ ⊣ rZ)

/-- The 2-cell `(lX ≫ rX) ≫ lY ⟶ lY` obtained from the counit of `lX ⊣ rX` and an identification of
`lY` with `lX ≫ h`. -/
@[expose] def action (h : X ⟶ Y) (γ : lX ≫ h ≅ lY) : (lX ≫ rX) ≫ lY ⟶ lY :=
  (lX ≫ rX) ◁ γ.inv ⊗≫ lX ◁ adjX.counit ▷ h ⊗≫ γ.hom

/-- The comparison `lX ≫ rX ⟶ lY ≫ rY` induced by `h : X ⟶ Y` and `lX ≫ h ≅ lY`. -/
@[expose] def comparison (h : X ⟶ Y) (γ : lX ≫ h ≅ lY) : lX ≫ rX ⟶ lY ≫ rY :=
  adjY.homEquiv₂ (action adjX h γ)

/-- Characterization of the comparison. -/
theorem eq_comparison_iff (h : X ⟶ Y) (γ : lX ≫ h ≅ lY) (σ : lX ≫ rX ⟶ lY ≫ rY) :
    σ = comparison adjX adjY h γ ↔ adjY.homEquiv₂.symm σ = action adjX h γ := by
  rw [comparison, Equiv.symm_apply_eq]

/-- The comparison only depends on `h` up to an isomorphism compatible with the identifications. -/
theorem comparison_congr {h h' : X ⟶ Y} (e : h ≅ h') (γ : lX ≫ h ≅ lY) (γ' : lX ≫ h' ≅ lY)
    (hγ : γ.hom = lX ◁ e.hom ≫ γ'.hom) :
    comparison adjX adjY h γ = comparison adjX adjY h' γ' := by
  obtain rfl : γ = whiskerLeftIso lX e ≪≫ γ' := Iso.ext hγ
  rw [comparison, comparison]
  congr 1
  rw [action, action]
  calc
    _ = (lX ≫ rX) ◁ γ'.inv ⊗≫ lX ◁ ((rX ≫ lX) ◁ e.inv ≫ adjX.counit ▷ h) ⊗≫
        lX ◁ e.hom ≫ γ'.hom := by
      simp only [Iso.trans_inv, Iso.trans_hom, whiskerLeftIso_inv, whiskerLeftIso_hom]
      bicategory
    _ = (lX ≫ rX) ◁ γ'.inv ⊗≫ lX ◁ adjX.counit ▷ h' ⊗≫ lX ◁ (e.inv ≫ e.hom) ≫ γ'.hom := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.inv_hom_id]; bicategory

/-- The comparison for the identity. -/
theorem comparison_id : comparison adjX adjX (𝟙 X) (ρ_ lX) = 𝟙 _ := by
  symm
  rw [eq_comparison_iff, action, Adjunction.homEquiv₂_symm_apply]
  bicategory

/-- Comparisons are compatible with composition. -/
theorem comparison_comp (h : X ⟶ Y) (γ : lX ≫ h ≅ lY) (k : Y ⟶ Z) (γ' : lY ≫ k ≅ lZ) :
    comparison adjX adjY h γ ≫ comparison adjY adjZ k γ' =
      comparison adjX adjZ (h ≫ k) ((α_ _ _ _).symm ≪≫ whiskerRightIso γ k ≪≫ γ') := by
  rw [eq_comparison_iff]
  have hσ := (eq_comparison_iff adjX adjY h γ _).1 rfl
  have hτ := (eq_comparison_iff adjY adjZ k γ' _).1 rfl
  generalize comparison adjX adjY h γ = σ at hσ ⊢
  generalize comparison adjY adjZ k γ' = τ at hτ ⊢
  calc
    adjZ.homEquiv₂.symm (σ ≫ τ) = σ ▷ lZ ≫ adjZ.homEquiv₂.symm τ := by
      simp only [Adjunction.homEquiv₂_symm_apply]; bicategory
    _ = (σ ▷ lZ ≫ (lY ≫ rY) ◁ γ'.inv) ⊗≫ lY ◁ adjY.counit ▷ k ⊗≫ γ'.hom := by
      rw [hτ, action]; bicategory
    _ = (lX ≫ rX) ◁ γ'.inv ⊗≫ adjY.homEquiv₂.symm σ ▷ k ⊗≫ γ'.hom := by
      rw [← whisker_exchange, Adjunction.homEquiv₂_symm_apply]; bicategory
    _ = _ := by
      rw [hσ, action, action]
      simp only [Iso.trans_inv, Iso.trans_hom, whiskerRightIso_inv, whiskerRightIso_hom,
        Iso.symm_hom, Iso.symm_inv]
      bicategory

/-- For a composite adjunction the comparison is given by the unit. -/
theorem comparison_comp_adjunction {h : X ⟶ Y} {h' : Y ⟶ X} (adj : h ⊣ h') :
    comparison adjX (adjX.comp adj) h (Iso.refl _) =
      lX ◁ ((λ_ rX).inv ≫ adj.unit ▷ rX ≫ (α_ h h' rX).hom) ≫ (α_ lX h (h' ≫ rX)).inv := by
  symm
  rw [eq_comparison_iff, action, Adjunction.homEquiv₂_symm_apply]
  calc
    _ = 𝟙 _ ⊗≫ lX ◁ (adj.unit ▷ (rX ≫ lX) ≫ (h ≫ h') ◁ adjX.counit) ▷ h ⊗≫
        lX ◁ h ◁ adj.counit ⊗≫ 𝟙 _ := by
      dsimp [Adjunction.comp]; bicategory
    _ = 𝟙 _ ⊗≫ lX ◁ adjX.counit ▷ h ⊗≫ lX ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by
      rw [adj.left_triangle]; simp only [Iso.refl_hom, Iso.refl_inv]; bicategory

end Comparison

end HigherToposTheory.ToposShape
