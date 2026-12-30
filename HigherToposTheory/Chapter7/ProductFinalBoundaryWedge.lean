module

public import HigherToposTheory.Chapter7.ProductFiniteLimits
public import LeanFormalizations.Quasicategories.CategoricalGluing
public import LeanFormalizations.Quasicategories.CategoricalProducts
public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction

/-!
# The wedge inside the final-object boundary of a product

In the proof of [HTT Lemma 7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=783)
(printed p. 765), after restricting a left exact functor `C × D → X` to the boundary
`K = (C₀ × D) ⊔_{C₀ × D₀} (C × D₀)` of HTT Lemma 7.3.3.4 (here `productFinalBoundary C D`),
one uses the contractibility of the Kan complexes `C₀` and `D₀` of final objects to pass
from `K` to the slices `C × {1_D}` and `{1_C} × D`.

This file proves the corresponding statement about simplicial sets. For final vertices
`c₀` of `C` and `d₀` of `D`, the inclusion of the wedge
`productWedge c₀ d₀ = ({c₀} × D) ∪ (C × {d₀})` into `productFinalBoundary C D` is a
categorical equivalence (`categoricalEquivalences_productWedge_le_productFinalBoundary`).
Consequently restriction `Fun(K, X) → Fun({c₀} × D ∪ C × {d₀}, X)` is a trivial Kan
fibration for every ∞-category `X` (`trivialKanFibrations_pre_productWedge_le_productFinalBoundary`).

The argument only uses the gluing of categorical equivalences along pushouts of subcomplexes:
`categoricalEquivalences_homOfLE_sup_left` treats `P ∪ Q ⊆ P ∪ Q'` when both `Q ⊆ Q'` and
`P ∩ Q ⊆ P ∩ Q'` are categorical equivalences.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem categoricalEquivalences_homOfLE_congr {Z : SSet.{u}} {A A' B B' : Z.Subcomplex}
    (hA : A = A') (hB : B = B') (h : A ≤ B) (h' : A' ≤ B')
    (H : categoricalEquivalences (Subcomplex.homOfLE h')) :
    categoricalEquivalences (Subcomplex.homOfLE h) := by
  subst hA hB
  exact H

/-- **Gluing along a union of subcomplexes.** If `Q ⊆ Q'` and `P ∩ Q ⊆ P ∩ Q'` are
categorical equivalences, then so is `P ∪ Q ⊆ P ∪ Q'`. -/
theorem categoricalEquivalences_homOfLE_sup_left {Z : SSet.{u}} (P : Z.Subcomplex)
    {Q Q' : Z.Subcomplex} (h : Q ≤ Q')
    (hPQ : categoricalEquivalences (Subcomplex.homOfLE (inf_le_inf_left P h)))
    (hQ : categoricalEquivalences (Subcomplex.homOfLE h)) :
    categoricalEquivalences (Subcomplex.homOfLE (sup_le_sup_left h P)) := by
  have sq₁ : Subcomplex.BicartSq (P ⊓ Q) (P ⊓ Q') Q ((P ⊓ Q') ⊔ Q) :=
    { sup_eq := rfl
      inf_eq := le_antisymm (le_inf (inf_le_left.trans inf_le_left) inf_le_right)
        (le_inf (inf_le_inf_left P h) inf_le_right) }
  have h₁ : categoricalEquivalences (Subcomplex.homOfLE sq₁.le₃₄) :=
    categoricalEquivalences_of_isPushout_of_mono sq₁.isPushout hPQ
  have hle : (P ⊓ Q') ⊔ Q ≤ Q' := sup_le inf_le_right h
  have h₂ : categoricalEquivalences (Subcomplex.homOfLE hle) :=
    categoricalEquivalences.of_precomp (Subcomplex.homOfLE sq₁.le₃₄) _ h₁ hQ
  have sq₂ : Subcomplex.BicartSq ((P ⊓ Q') ⊔ Q) Q' (P ⊔ Q) (P ⊔ Q') :=
    { sup_eq := le_antisymm (sup_le le_sup_right (sup_le le_sup_left (h.trans le_sup_right)))
        (sup_le (le_sup_left.trans le_sup_right) le_sup_left)
      inf_eq := by
        apply le_antisymm
        · intro n x ⟨hx₁, hx₂⟩
          rcases hx₂ with hx₂ | hx₂
          · exact Or.inl ⟨hx₂, hx₁⟩
          · exact Or.inr hx₂
        · exact le_inf hle (sup_le (inf_le_left.trans le_sup_left) le_sup_right) }
  exact categoricalEquivalences_of_isPushout_of_mono sq₂.isPushout h₂

/-- The product of two categorical-equivalence inclusions of subcomplexes is a
categorical-equivalence inclusion of product subcomplexes. -/
theorem categoricalEquivalences_homOfLE_prod {X Y : SSet.{u}} {A A' : X.Subcomplex}
    {B B' : Y.Subcomplex} (hA : A ≤ A') (hB : B ≤ B')
    (h₁ : categoricalEquivalences (Subcomplex.homOfLE hA))
    (h₂ : categoricalEquivalences (Subcomplex.homOfLE hB)) :
    categoricalEquivalences (Subcomplex.homOfLE (Subcomplex.prod_monotone hA hB)) := by
  have e : Subcomplex.homOfLE (Subcomplex.prod_monotone hA hB) =
      (Subcomplex.prodIso A B).hom ≫ (Subcomplex.homOfLE hA ⊗ₘ Subcomplex.homOfLE hB) ≫
        (Subcomplex.prodIso A' B').inv := rfl
  rw [e]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.tensorHom h₁ h₂)
      (categoricalEquivalences.of_isIso _))

private theorem prod_inf_prod {X Y : SSet.{u}} (A A' : X.Subcomplex) (B B' : Y.Subcomplex) :
    A.prod B ⊓ A'.prod B' = (A ⊓ A').prod (B ⊓ B') := by
  ext n x
  constructor
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
    exact ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
  · rintro ⟨⟨h₁, h₃⟩, ⟨h₂, h₄⟩⟩
    exact ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩

/-- The subcomplex `{x} ⊆ X` spanned by a vertex. -/
abbrev vertexSubcomplex {X : SSet.{u}} (x : X _⦋0⦌) : X.Subcomplex :=
  Subcomplex.range (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ X)

instance {X : SSet.{u}} (x : X _⦋0⦌) :
    Mono (SSet.yonedaEquiv.symm x : (Δ[0] : SSet.{u}) ⟶ X) :=
  ⟨fun _ _ _ ↦ SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩

theorem vertexSubcomplex_le_iff {X : SSet.{u}} (x : X _⦋0⦌) (A : X.Subcomplex) :
    vertexSubcomplex x ≤ A ↔ x ∈ A.obj (op ⦋0⦌) := by
  rw [vertexSubcomplex, Subcomplex.range_eq_ofSimplex, Equiv.apply_symm_apply,
    Subcomplex.ofSimplex_le_iff]

theorem mem_vertexSubcomplex_zero_iff {X : SSet.{u}} (x y : X _⦋0⦌) :
    y ∈ (vertexSubcomplex x).obj (op ⦋0⦌) ↔ y = x := by
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro rfl
    exact ⟨SSet.yonedaEquiv (𝟙 _), by simp⟩

/-- If `A ⊆ X` is contractible (its map to the point is a trivial Kan fibration), then the
inclusion of any of its vertices is a categorical equivalence. -/
theorem categoricalEquivalences_vertexSubcomplex_le {X : SSet.{u}} (A : X.Subcomplex)
    {x : X _⦋0⦌} (hx : x ∈ A.obj (op ⦋0⦌))
    (hA : trivialKanFibrations (terminal.from (A : SSet.{u}))) :
    categoricalEquivalences (Subcomplex.homOfLE ((vertexSubcomplex_le_iff x A).2 hx)) := by
  let f : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm x
  have ht : categoricalEquivalences (terminal.from (A : SSet.{u})) := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hA
  have hst : categoricalEquivalences
      ((Subcomplex.toRange f ≫ Subcomplex.homOfLE ((vertexSubcomplex_le_iff x A).2 hx)) ≫
        terminal.from (A : SSet.{u})) := by
    have : IsIso ((Subcomplex.toRange f ≫ Subcomplex.homOfLE ((vertexSubcomplex_le_iff x A).2 hx)) ≫
        terminal.from (A : SSet.{u})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact categoricalEquivalences.of_isIso _
  have hs := categoricalEquivalences.of_postcomp _ _ ht hst
  exact categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso _) hs

/-- The wedge `({c₀} × D) ∪ (C × {d₀}) ⊆ C × D`. -/
abbrev productWedge {C D : SSet.{u}} (c₀ : C _⦋0⦌) (d₀ : D _⦋0⦌) : (C ⊗ D).Subcomplex :=
  (vertexSubcomplex c₀).prod ⊤ ⊔ (⊤ : C.Subcomplex).prod (vertexSubcomplex d₀)

/-- The boundary of HTT Lemma 7.3.3.4 as a union of product subcomplexes. -/
theorem productFinalBoundary_eq (C D : SSet.{u}) :
    productFinalBoundary C D =
      (finalObjectsSubcategory C).prod ⊤ ⊔ (⊤ : C.Subcomplex).prod (finalObjectsSubcategory D) := by
  have hι {Z : SSet.{u}} (A : Z.Subcomplex) : Subcomplex.range A.ι = A := by
    ext n x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hid (Z : SSet.{u}) : Subcomplex.range (𝟙 Z) = ⊤ := Subcomplex.range_eq_top _
  rw [productFinalBoundary, Subcomplex.range_tensorHom, Subcomplex.range_tensorHom, hι, hι, hid,
    hid]

theorem mem_finalObjectsSubcategory {C : SSet.{u}} {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) :
    c₀ ∈ (finalObjectsSubcategory C).obj (op ⦋0⦌) := by
  rw [finalObjectsSubcategory, mem_fullSubcategory_obj_zero]
  exact (stronglyFinal_iff_isFinal _).2 hc₀

private theorem trivialKanFibrations_finalObjectsSubcategory {C : SSet.{u}} {c₀ : C _⦋0⦌}
    (hc₀ : IsFinal C c₀) :
    trivialKanFibrations (terminal.from (finalObjectsSubcategory C : SSet.{u})) :=
  (fullSubcategory_stronglyFinal_contractibleKan
    ⟨SSet.HomotopyCategory.mk c₀, (stronglyFinal_iff_isFinal _).2 hc₀⟩).2

private theorem categoricalEquivalences_homOfLE_refl {Z : SSet.{u}} (A : Z.Subcomplex) :
    categoricalEquivalences (Subcomplex.homOfLE (le_refl A)) :=
  categoricalEquivalences.id_mem _

theorem productWedge_le_productFinalBoundary {C D : SSet.{u}} {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀)
    {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀) :
    productWedge c₀ d₀ ≤ productFinalBoundary C D := by
  rw [productFinalBoundary_eq]
  exact sup_le
    ((Subcomplex.prod_monotone ((vertexSubcomplex_le_iff _ _).2 (mem_finalObjectsSubcategory hc₀))
      le_rfl).trans le_sup_left)
    ((Subcomplex.prod_monotone le_rfl
      ((vertexSubcomplex_le_iff _ _).2 (mem_finalObjectsSubcategory hd₀))).trans le_sup_right)

/-- **The wedge in the final-object boundary.** For final vertices `c₀` of `C` and `d₀` of `D`,
the inclusion `({c₀} × D) ∪ (C × {d₀}) ⊆ (C₀ × D) ∪ (C × D₀)` is a categorical equivalence. -/
theorem categoricalEquivalences_productWedge_le_productFinalBoundary {C D : SSet.{u}}
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀) :
    categoricalEquivalences
      (Subcomplex.homOfLE (productWedge_le_productFinalBoundary hc₀ hd₀)) := by
  have hc : vertexSubcomplex c₀ ≤ finalObjectsSubcategory C :=
    (vertexSubcomplex_le_iff _ _).2 (mem_finalObjectsSubcategory hc₀)
  have hd : vertexSubcomplex d₀ ≤ finalObjectsSubcategory D :=
    (vertexSubcomplex_le_iff _ _).2 (mem_finalObjectsSubcategory hd₀)
  have ec : categoricalEquivalences (Subcomplex.homOfLE hc) :=
    categoricalEquivalences_vertexSubcomplex_le _ (mem_finalObjectsSubcategory hc₀)
      (trivialKanFibrations_finalObjectsSubcategory hc₀)
  have ed : categoricalEquivalences (Subcomplex.homOfLE hd) :=
    categoricalEquivalences_vertexSubcomplex_le _ (mem_finalObjectsSubcategory hd₀)
      (trivialKanFibrations_finalObjectsSubcategory hd₀)
  have eC := categoricalEquivalences_homOfLE_refl (⊤ : C.Subcomplex)
  have eD := categoricalEquivalences_homOfLE_refl (⊤ : D.Subcomplex)
  -- Step 1: `({c₀} × D) ∪ (C × {d₀}) ⊆ ({c₀} × D) ∪ (C × D₀)`.
  let P₁ : (C ⊗ D).Subcomplex := (vertexSubcomplex c₀).prod ⊤
  let Q₁ : (C ⊗ D).Subcomplex := (⊤ : C.Subcomplex).prod (vertexSubcomplex d₀)
  let Q₁' : (C ⊗ D).Subcomplex := (⊤ : C.Subcomplex).prod (finalObjectsSubcategory D)
  have h₁ : Q₁ ≤ Q₁' := Subcomplex.prod_monotone le_rfl hd
  have hi₁ : (vertexSubcomplex c₀).prod (vertexSubcomplex d₀) ≤
      (vertexSubcomplex c₀).prod (finalObjectsSubcategory D) :=
    Subcomplex.prod_monotone le_rfl hd
  have step₁ : categoricalEquivalences (Subcomplex.homOfLE (sup_le_sup_left h₁ P₁)) :=
    categoricalEquivalences_homOfLE_sup_left P₁ h₁
      (categoricalEquivalences_homOfLE_congr
        (by simp only [P₁, Q₁, prod_inf_prod, inf_top_eq, top_inf_eq])
        (by simp only [P₁, Q₁', prod_inf_prod, inf_top_eq, top_inf_eq])
        (inf_le_inf_left P₁ h₁) hi₁
        (categoricalEquivalences_homOfLE_prod le_rfl hd (categoricalEquivalences_homOfLE_refl _) ed))
      (categoricalEquivalences_homOfLE_prod le_rfl hd eC ed)
  -- Step 2: `(C × D₀) ∪ ({c₀} × D) ⊆ (C × D₀) ∪ (C₀ × D)`.
  let Q₂ : (C ⊗ D).Subcomplex := (vertexSubcomplex c₀).prod ⊤
  let Q₂' : (C ⊗ D).Subcomplex := (finalObjectsSubcategory C).prod ⊤
  have h₂ : Q₂ ≤ Q₂' := Subcomplex.prod_monotone hc le_rfl
  have hi₂ : (vertexSubcomplex c₀).prod (finalObjectsSubcategory D) ≤
      (finalObjectsSubcategory C).prod (finalObjectsSubcategory D) :=
    Subcomplex.prod_monotone hc le_rfl
  have step₂ : categoricalEquivalences (Subcomplex.homOfLE (sup_le_sup_left h₂ Q₁')) :=
    categoricalEquivalences_homOfLE_sup_left Q₁' h₂
      (categoricalEquivalences_homOfLE_congr
        (by simp only [Q₁', Q₂, prod_inf_prod, inf_top_eq, top_inf_eq])
        (by simp only [Q₁', Q₂', prod_inf_prod, inf_top_eq, top_inf_eq])
        (inf_le_inf_left Q₁' h₂) hi₂
        (categoricalEquivalences_homOfLE_prod hc le_rfl ec
          (categoricalEquivalences_homOfLE_refl _)))
      (categoricalEquivalences_homOfLE_prod hc le_rfl ec eD)
  have hW₁ : P₁ ⊔ Q₁' = Q₁' ⊔ Q₂ := sup_comm _ _
  have hK : productFinalBoundary C D = Q₁' ⊔ Q₂' :=
    (productFinalBoundary_eq C D).trans (sup_comm _ _)
  have hle₂ : P₁ ⊔ Q₁' ≤ productFinalBoundary C D := by
    rw [hW₁, hK]
    exact sup_le_sup_left h₂ Q₁'
  have step₂' : categoricalEquivalences (Subcomplex.homOfLE hle₂) :=
    categoricalEquivalences_homOfLE_congr hW₁ hK hle₂ (sup_le_sup_left h₂ Q₁') step₂
  have e : Subcomplex.homOfLE (productWedge_le_productFinalBoundary hc₀ hd₀) =
      Subcomplex.homOfLE (sup_le_sup_left h₁ P₁) ≫ Subcomplex.homOfLE hle₂ := rfl
  rw [e]
  exact categoricalEquivalences.comp_mem _ _ step₁ step₂'

/-- Restriction from the final-object boundary to the wedge is a trivial Kan fibration of
functor ∞-categories. -/
theorem trivialKanFibrations_pre_productWedge_le_productFinalBoundary {C D : SSet.{u}}
    {c₀ : C _⦋0⦌} (hc₀ : IsFinal C c₀) {d₀ : D _⦋0⦌} (hd₀ : IsFinal D d₀)
    (X : SSet.{u}) [X.Quasicategory] :
    trivialKanFibrations
      ((pre (Subcomplex.homOfLE (productWedge_le_productFinalBoundary hc₀ hd₀))).app X) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  exact (categoricalEquivalences_iff_rlp_monomorphisms_pre _).1
    (categoricalEquivalences_productWedge_le_productFinalBoundary hc₀ hd₀) X

end

end HigherToposTheory
