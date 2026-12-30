module

public import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalization
public import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalization

/-!
# The Grothendieck construction of a poset-indexed diagram of enriched categories

[HTT Definition A.3.5.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913),
April 2017, printed p. 895.

For a partially ordered set `A` and a diagram `p : A ⥤ Cat_S`, `a ↦ C_a`, the enriched
category `Groth(p)` has the pairs `(a, C)` with `C ∈ C_a` as objects. Its Hom objects are
`Map((a, C), (a', C')) = Map_{C_a'}(p_{a a'} C, C')` if `a ≤ a'` and an initial object
otherwise. Composition uses the functoriality of `p`.

* `groth p` is `Groth(p)`, and `grothFiltration p` is its `A`-filtration `(a, C) ↦ a`.
* `grothW p` is the family `W(p)` of the morphisms `(a, C) ⟶ (b, p_{a b} C)` corresponding
  to identities.
* `grothProj p a : Groth(p)≤a ⟶ C_a` is `π_a`, `(b, C) ↦ p_{b a} C`. It carries the members
  of `W(p)_a` to identities (`grothW_proj`), so it extends to `π̄_a` on the localization
  (`grothProjLocalized`). The `π̄_a` form a map of diagrams `χ(p) ⟶ p` (`grothProjTrans`).

`grothSection p a : C_a ⟶ Groth(p)≤a`, `C ↦ (a, C)`, is a section of `π_a`
(`grothSection_grothProj`). With it, `weakEquivalence_grothProjLocalized_iff` reduces
[HTT Lemma A.3.5.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=914) to the
criterion `weakEquivalence_retractionLocalization_iff` from the proof of Lemma A.3.5.6. That
criterion is not verified here.

The extension `π̄_a` uses a factorization `[1] ⟶ E ⟶ J` of the walking arrow through the
walking isomorphism, as in Notation A.3.5.1.

The section `GrothendieckCore` has the composition and identity laws for Hom objects of the
form `Map(F c, d)`, indexed by equalities of enriched functors such as `p.map_comp`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

namespace GrothendieckCore

section Core

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- Composition `Map(F c, d) ⊗ Map(G d, k) ⟶ Map(H c, k)` along an equality `F ⋙ G = H` of
enriched functors. -/
def compCore {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {G : EnrichedFunctor V Y Z}
    {H : EnrichedFunctor V X Z} (e : F.comp V G = H) (c : X) (d : Y) (k : Z) :
    ((F.obj c ⟶[V] d) ⊗ (G.obj d ⟶[V] k)) ⟶ (H.obj c ⟶[V] k) :=
  (G.map _ _ ▷ _) ≫ eComp V _ _ _ ≫ eqToHom (by subst e; rfl)

theorem compCore_rfl {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] (F : EnrichedFunctor V X Y) (G : EnrichedFunctor V Y Z)
    (c : X) (d : Y) (k : Z) :
    compCore (rfl : F.comp V G = F.comp V G) c d k = (G.map _ _ ▷ _) ≫ eComp V _ _ _ := by
  simp only [compCore]
  exact congrArg (_ ≫ ·) (Category.comp_id _)

theorem compCore_assoc_aux {Y Z : Type w} [EnrichedCategory V Y] [EnrichedCategory V Z]
    (K : EnrichedFunctor V Y Z) (y₀ y₁ y₂ : Y) (z : Z) {P : V} (g : P ⟶ (y₀ ⟶[V] y₁)) :
    (α_ _ _ _).inv ≫ ((g ▷ _ ≫ eComp V y₀ y₁ y₂) ▷ (K.obj y₂ ⟶[V] z)) ≫
        (K.map y₀ y₂ ▷ _) ≫ eComp V (K.obj y₀) (K.obj y₂) z =
      P ◁ (K.map y₁ y₂ ▷ _ ≫ eComp V (K.obj y₁) (K.obj y₂) z) ≫
        ((g ≫ K.map y₀ y₁) ▷ _) ≫ eComp V (K.obj y₀) (K.obj y₁) z := by
  rw [← comp_whiskerRight_assoc, Category.assoc, EnrichedFunctor.map_comp, tensorHom_def,
    comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    Category.assoc, ← associator_inv_naturality_left_assoc,
    ← associator_inv_naturality_left_assoc, ← associator_inv_naturality_middle_assoc, e_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]
  simp only [whisker_exchange_assoc, comp_whiskerRight, Category.assoc]

theorem compCore_eq {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {G : EnrichedFunctor V Y Z}
    {H : EnrichedFunctor V X Z} (e : F.comp V G = H) (c : X) (d : Y) (k : Z) :
    compCore e c d k = compCore rfl c d k ≫ eqToHom (by subst e; rfl) := by
  subst e
  simp

/-- Associativity of `compCore`. -/
theorem compCore_assoc {X₀ X₁ X₂ X₃ : Type w} [EnrichedCategory V X₀] [EnrichedCategory V X₁]
    [EnrichedCategory V X₂] [EnrichedCategory V X₃]
    {F₀₁ : EnrichedFunctor V X₀ X₁} {F₁₂ : EnrichedFunctor V X₁ X₂}
    {F₂₃ : EnrichedFunctor V X₂ X₃} {F₀₂ : EnrichedFunctor V X₀ X₂}
    {F₁₃ : EnrichedFunctor V X₁ X₃} {F₀₃ : EnrichedFunctor V X₀ X₃}
    (e₀₁₂ : F₀₁.comp V F₁₂ = F₀₂) (e₁₂₃ : F₁₂.comp V F₂₃ = F₁₃)
    (e₀₂₃ : F₀₂.comp V F₂₃ = F₀₃) (e₀₁₃ : F₀₁.comp V F₁₃ = F₀₃)
    (c₀ : X₀) (c₁ : X₁) (c₂ : X₂) (c₃ : X₃) :
    (α_ _ _ _).inv ≫ compCore e₀₁₂ c₀ c₁ c₂ ▷ _ ≫ compCore e₀₂₃ c₀ c₂ c₃ =
      _ ◁ compCore e₁₂₃ c₁ c₂ c₃ ≫ compCore e₀₁₃ c₀ c₁ c₃ := by
  subst e₀₁₂ e₁₂₃ e₀₂₃
  rw [compCore_eq e₀₁₃, compCore_rfl, compCore_rfl, compCore_rfl, compCore_rfl]
  erw [eqToHom_refl, Category.comp_id]
  exact compCore_assoc_aux F₂₃ (F₁₂.obj (F₀₁.obj c₀)) (F₁₂.obj c₁) c₂ c₃ (F₁₂.map _ _)

/-- The identity `𝟙 ⟶ Map(I c, c)` along an equality `𝟙 = I` of enriched functors. -/
def idCore {X : Type w} [EnrichedCategory V X] {I : EnrichedFunctor V X X}
    (e : EnrichedFunctor.id V X = I) (c : X) : 𝟙_ V ⟶ (I.obj c ⟶[V] c) :=
  eId V c ≫ eqToHom (by subst e; rfl)

theorem idCore_rfl {X : Type w} [EnrichedCategory V X] (c : X) :
    idCore (rfl : EnrichedFunctor.id V X = EnrichedFunctor.id V X) c = eId V c := by
  simp only [idCore]
  exact Category.comp_id _

theorem idCore_compCore {X Y : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    {I : EnrichedFunctor V X X} {F : EnrichedFunctor V X Y}
    (e : EnrichedFunctor.id V X = I) (e' : I.comp V F = F) (c : X) (d : Y) :
    (λ_ _).inv ≫ idCore e c ▷ _ ≫ compCore e' c c d = 𝟙 _ := by
  subst e
  rw [idCore_rfl, compCore_eq e', compCore_rfl]
  erw [eqToHom_refl, Category.comp_id, ← comp_whiskerRight_assoc]
  erw [EnrichedFunctor.map_id]
  exact e_id_comp V _ _

theorem compCore_idCore {X Y : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    {I : EnrichedFunctor V Y Y} {F : EnrichedFunctor V X Y}
    (e : EnrichedFunctor.id V Y = I) (e' : F.comp V I = F) (c : X) (d : Y) :
    (ρ_ _).inv ≫ _ ◁ idCore e d ≫ compCore e' c d d = 𝟙 _ := by
  subst e
  rw [idCore_rfl, compCore_eq e', compCore_rfl]
  erw [eqToHom_refl, Category.comp_id, EnrichedFunctor.id_map, id_whiskerRight, Category.id_comp]
  exact e_comp_id V _ _

/-- The map `Map(F c, d) ⟶ Map(L c, K d)` induced by `K`, along an equality `F ⋙ K = L`. -/
def mapCore {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {K : EnrichedFunctor V Y Z}
    {L : EnrichedFunctor V X Z} (e : F.comp V K = L) (c : X) (d : Y) :
    (F.obj c ⟶[V] d) ⟶ (L.obj c ⟶[V] K.obj d) :=
  K.map _ _ ≫ eqToHom (by subst e; rfl)

theorem mapCore_eq {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {K : EnrichedFunctor V Y Z}
    {L : EnrichedFunctor V X Z} (e : F.comp V K = L) (c : X) (d : Y) :
    mapCore e c d = K.map _ _ ≫ eqToHom (by subst e; rfl) := rfl

theorem compCore_map_aux {Y Z : Type w} [EnrichedCategory V Y] [EnrichedCategory V Z]
    (K : EnrichedFunctor V Y Z) (y₀ y₁ y₂ : Y) {P : V} (g : P ⟶ (y₀ ⟶[V] y₁)) :
    (g ▷ _ ≫ eComp V y₀ y₁ y₂) ≫ K.map y₀ y₂ =
      ((g ≫ K.map y₀ y₁) ⊗ₘ K.map y₁ y₂) ≫ eComp V _ _ _ := by
  rw [Category.assoc, EnrichedFunctor.map_comp, ← Category.assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom, Category.id_comp]

theorem idCore_mapCore {X Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Z]
    {I : EnrichedFunctor V X X} {K : EnrichedFunctor V X Z} {L : EnrichedFunctor V X Z}
    (e₀ : EnrichedFunctor.id V X = I) (e : I.comp V K = L) (c : X) :
    idCore e₀ c ≫ mapCore e c c = eId V (L.obj c) ≫ eqToHom (by subst e₀ e; rfl) := by
  subst e₀ e
  rw [idCore_rfl, mapCore_eq]
  show eId V c ≫ K.map c c ≫ 𝟙 _ = eId V (K.obj c) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  exact K.map_id c

theorem compCore_mapCore {X₀ X₁ X₂ Z : Type w} [EnrichedCategory V X₀]
    [EnrichedCategory V X₁] [EnrichedCategory V X₂] [EnrichedCategory V Z]
    {F₀₁ : EnrichedFunctor V X₀ X₁} {F₁₂ : EnrichedFunctor V X₁ X₂}
    {F₀₂ : EnrichedFunctor V X₀ X₂} {K₀ : EnrichedFunctor V X₀ Z}
    {K₁ : EnrichedFunctor V X₁ Z} {K₂ : EnrichedFunctor V X₂ Z}
    (e₁ : F₀₁.comp V F₁₂ = F₀₂) (e₂ : F₀₂.comp V K₂ = K₀) (e₃ : F₀₁.comp V K₁ = K₀)
    (e₄ : F₁₂.comp V K₂ = K₁) (c : X₀) (d : X₁) (k : X₂) :
    compCore e₁ c d k ≫ mapCore e₂ c k = (mapCore e₃ c d ⊗ₘ mapCore e₄ d k) ≫ eComp V _ _ _ := by
  subst e₁ e₄ e₂
  rw [compCore_rfl, mapCore_eq, mapCore_eq e₃, mapCore_eq]
  erw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id,
    Category.comp_id]
  exact compCore_map_aux K₂ (F₁₂.obj (F₀₁.obj c)) (F₁₂.obj d) k (F₁₂.map _ _)

theorem eId_mapCore {X Y Z : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] {F : EnrichedFunctor V X Y} {K : EnrichedFunctor V Y Z}
    {L : EnrichedFunctor V X Z} (e : F.comp V K = L) (c : X) :
    eId V (F.obj c) ≫ mapCore e c (F.obj c) =
      eId V (K.obj (F.obj c)) ≫ eqToHom (by subst e; rfl) := by
  subst e
  rw [mapCore_eq]
  show eId V (F.obj c) ≫ K.map _ _ ≫ 𝟙 _ = eId V (K.obj (F.obj c)) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id]
  exact K.map_id _

theorem mapCore_comp {X Y Z Z' : Type w} [EnrichedCategory V X] [EnrichedCategory V Y]
    [EnrichedCategory V Z] [EnrichedCategory V Z'] {F : EnrichedFunctor V X Y}
    {K₁ : EnrichedFunctor V Y Z'} {L₁ : EnrichedFunctor V X Z'} {K₂ : EnrichedFunctor V Y Z}
    {L₂ : EnrichedFunctor V X Z} {M : EnrichedFunctor V Z Z'}
    (e₁ : F.comp V K₁ = L₁) (e₂ : F.comp V K₂ = L₂) (e₃ : K₂.comp V M = K₁)
    (e₄ : L₂.comp V M = L₁) (c : X) (d : Y)
    (h : (L₁.obj c ⟶[V] K₁.obj d) = (M.obj (L₂.obj c) ⟶[V] M.obj (K₂.obj d))) :
    mapCore e₁ c d ≫ eqToHom h = mapCore e₂ c d ≫ M.map _ _ := by
  subst e₃ e₄ e₂
  rw [mapCore_eq e₁, mapCore_eq]
  exact (Category.comp_id _).trans ((Category.comp_id _).trans
    (congrArg (· ≫ M.map _ _) (Category.comp_id _).symm))

theorem section_comp_aux {X : Type w} [EnrichedCategory V X] {I : EnrichedFunctor V X X}
    (e₀ : EnrichedFunctor.id V X = I) (e : I.comp V I = I) (c d k : X) {Hcd Hdk Hck : V}
    (E₁ : (c ⟶[V] d) = Hcd) (E₂ : (d ⟶[V] k) = Hdk) (E₃ : (c ⟶[V] k) = Hck)
    (F₁ : Hcd = (I.obj c ⟶[V] d)) (F₂ : Hdk = (I.obj d ⟶[V] k)) (F₃ : Hck = (I.obj c ⟶[V] k)) :
    eComp V c d k ≫ eqToHom E₃ =
      (eqToHom E₁ ⊗ₘ eqToHom E₂) ≫ (eqToHom F₁ ⊗ₘ eqToHom F₂) ≫ compCore e c d k ≫
        eqToHom F₃.symm := by
  subst e₀ E₁ E₂ E₃
  rw [compCore_eq e, compCore_rfl]
  repeat' erw [eqToHom_refl]
  refine (Category.comp_id _).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _).symm)
  refine Eq.trans ?_ (Category.id_comp _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  refine Eq.trans ?_ (Category.comp_id _).symm
  exact ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _)).symm

theorem section_proj_aux {X : Type w} [EnrichedCategory V X] {I : EnrichedFunctor V X X}
    (e₀ : EnrichedFunctor.id V X = I) (e : I.comp V I = I) (c d : X) {H : V}
    (E : (c ⟶[V] d) = H) (F : H = (I.obj c ⟶[V] d))
    (G : (I.obj c ⟶[V] I.obj d) = (c ⟶[V] d)) :
    (eqToHom E ≫ eqToHom F ≫ mapCore e c d) ≫ eqToHom G = 𝟙 _ := by
  subst e₀ E
  rw [mapCore_eq]
  repeat' erw [eqToHom_refl]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans ((Category.id_comp _).trans
    (Category.comp_id _)))

end Core

section Conj

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

theorem conj_assoc {M₀₁ M₁₂ M₂₃ M₀₂ M₁₃ M₀₃ H₀₁ H₁₂ H₂₃ H₀₂ H₁₃ H₀₃ : V}
    (e₀₁ : H₀₁ = M₀₁) (e₁₂ : H₁₂ = M₁₂) (e₂₃ : H₂₃ = M₂₃) (e₀₂ : H₀₂ = M₀₂)
    (e₁₃ : H₁₃ = M₁₃) (e₀₃ : H₀₃ = M₀₃)
    (c₀₁₂ : M₀₁ ⊗ M₁₂ ⟶ M₀₂) (c₀₂₃ : M₀₂ ⊗ M₂₃ ⟶ M₀₃) (c₁₂₃ : M₁₂ ⊗ M₂₃ ⟶ M₁₃)
    (c₀₁₃ : M₀₁ ⊗ M₁₃ ⟶ M₀₃)
    (h : (α_ _ _ _).inv ≫ c₀₁₂ ▷ _ ≫ c₀₂₃ = _ ◁ c₁₂₃ ≫ c₀₁₃) :
    (α_ _ _ _).inv ≫ ((eqToHom e₀₁ ⊗ₘ eqToHom e₁₂) ≫ c₀₁₂ ≫ eqToHom e₀₂.symm) ▷ H₂₃ ≫
        (eqToHom e₀₂ ⊗ₘ eqToHom e₂₃) ≫ c₀₂₃ ≫ eqToHom e₀₃.symm =
      H₀₁ ◁ ((eqToHom e₁₂ ⊗ₘ eqToHom e₂₃) ≫ c₁₂₃ ≫ eqToHom e₁₃.symm) ≫
        (eqToHom e₀₁ ⊗ₘ eqToHom e₁₃) ≫ c₀₁₃ ≫ eqToHom e₀₃.symm := by
  subst e₀₁ e₁₂ e₂₃ e₀₂ e₁₃ e₀₃
  simpa using h

theorem conj_id_comp {M₀₀ M₀₁ H₀₀ H₀₁ : V} (e₀₀ : H₀₀ = M₀₀) (e₀₁ : H₀₁ = M₀₁)
    (i : 𝟙_ V ⟶ M₀₀) (c : M₀₀ ⊗ M₀₁ ⟶ M₀₁) (h : (λ_ _).inv ≫ i ▷ _ ≫ c = 𝟙 _) :
    (λ_ _).inv ≫ (i ≫ eqToHom e₀₀.symm) ▷ _ ≫ (eqToHom e₀₀ ⊗ₘ eqToHom e₀₁) ≫ c ≫
      eqToHom e₀₁.symm = 𝟙 H₀₁ := by
  subst e₀₀ e₀₁
  simpa using h

theorem conj_comp_id {M₁₁ M₀₁ H₁₁ H₀₁ : V} (e₁₁ : H₁₁ = M₁₁) (e₀₁ : H₀₁ = M₀₁)
    (i : 𝟙_ V ⟶ M₁₁) (c : M₀₁ ⊗ M₁₁ ⟶ M₀₁) (h : (ρ_ _).inv ≫ _ ◁ i ≫ c = 𝟙 _) :
    (ρ_ _).inv ≫ _ ◁ (i ≫ eqToHom e₁₁.symm) ≫ (eqToHom e₀₁ ⊗ₘ eqToHom e₁₁) ≫ c ≫
      eqToHom e₀₁.symm = 𝟙 H₀₁ := by
  subst e₁₁ e₀₁
  simpa using h

theorem conj_map {Mxy Myz Mxz Hxy Hyz Hxz T₁ T₂ T : V} (exy : Hxy = Mxy) (eyz : Hyz = Myz)
    (exz : Hxz = Mxz) (c : Mxy ⊗ Myz ⟶ Mxz) (mxz : Mxz ⟶ T) (mxy : Mxy ⟶ T₁)
    (myz : Myz ⟶ T₂) (c' : T₁ ⊗ T₂ ⟶ T) (h : c ≫ mxz = (mxy ⊗ₘ myz) ≫ c') :
    ((eqToHom exy ⊗ₘ eqToHom eyz) ≫ c ≫ eqToHom exz.symm) ≫ (eqToHom exz ≫ mxz) =
      ((eqToHom exy ≫ mxy) ⊗ₘ (eqToHom eyz ≫ myz)) ≫ c' := by
  subst exy eyz exz
  simpa using h

omit [MonoidalCategory V] in
theorem conj_cancel {X M H T : V} (e : H = M) (i : X ⟶ M) (m : M ⟶ T) :
    (i ≫ eqToHom e.symm) ≫ eqToHom e ≫ m = i ≫ m := by
  subst e
  simp

omit [MonoidalCategory V] in
theorem comp_eqToHom_eqToHom_self {X Y Z : V} (i : X ⟶ Y) (e₁ : Y = Z) (e₂ : Z = Y) :
    (i ≫ eqToHom e₁) ≫ eqToHom e₂ = i := by
  subst e₁
  simp

end Conj

end GrothendieckCore

open GrothendieckCore

theorem grothendieck_selectObject_comp {V : Type u} [Category.{w} V] [MonoidalCategory V]
    {D D' : EnrichedCat.{w,u,w} V} (d : D) (G : D ⟶ D') :
    selectObject V d ≫ G = selectObject V (G.obj d) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) fun _ _ ↦ (Category.comp_id _).trans (G.map_id d)

section Grothendieck

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {A : Type w} [PartialOrder A] (p : A ⥤ EnrichedCat.{w,u,w} V)

/-- HTT Definition A.3.5.11 (1): the objects `(a, C)` of `Groth(p)`, with `C ∈ C_a`. -/
def GrothObj : Type w := Σ a : A, p.obj a

variable {p} in
theorem grothComp_eq {a b c : A} (h : a ≤ b) (h' : b ≤ c) :
    (p.map (homOfLE h)).comp V (p.map (homOfLE h')) = p.map (homOfLE (h.trans h')) :=
  (p.map_comp (homOfLE h) (homOfLE h')).symm

variable {p} in
theorem grothId_eq (a : A) : EnrichedFunctor.id V (p.obj a) = p.map (homOfLE le_rfl) :=
  (p.map_id a).symm

variable [HasInitial V]

open Classical in
/-- HTT Definition A.3.5.11 (2): `Map((a, C), (a', C'))` is `Map_{C_a'}(p_{a a'} C, C')`
if `a ≤ a'` and an initial object otherwise. -/
def grothHom (x y : GrothObj p) : V :=
  if h : x.1 ≤ y.1 then ((p.map (homOfLE h)).obj x.2 ⟶[V] y.2) else ⊥_ V

variable {p}

theorem grothHom_of_le {x y : GrothObj p} (h : x.1 ≤ y.1) :
    grothHom p x y = ((p.map (homOfLE h)).obj x.2 ⟶[V] y.2) := by
  simp [grothHom, h]

/-- The Hom object against the order is initial. -/
def grothHomIsInitial {x y : GrothObj p} (h : ¬ x.1 ≤ y.1) : IsInitial (grothHom p x y) :=
  initialIsInitial.ofIso (eqToIso (by simp [grothHom, h]))

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

variable (p) in
open Classical in
/-- HTT Definition A.3.5.11 (3): composition in `Groth(p)`. -/
def grothComp (x y z : GrothObj p) : grothHom p x y ⊗ grothHom p y z ⟶ grothHom p x z :=
  if hxy : x.1 ≤ y.1 then
    if hyz : y.1 ≤ z.1 then
      (eqToHom (grothHom_of_le hxy) ⊗ₘ eqToHom (grothHom_of_le hyz)) ≫
        compCore (grothComp_eq hxy hyz) x.2 y.2 z.2 ≫ eqToHom (grothHom_of_le (hxy.trans hyz)).symm
    else ((grothHomIsInitial hyz).isInitialObj (tensorLeft _) _).to _
  else ((grothHomIsInitial hxy).isInitialObj (tensorRight _) _).to _

variable (p) in
/-- The identities of `Groth(p)`. -/
def grothId (x : GrothObj p) : 𝟙_ V ⟶ grothHom p x x :=
  idCore (grothId_eq x.1) x.2 ≫ eqToHom (grothHom_of_le le_rfl).symm

theorem grothComp_of_le {x y z : GrothObj p} (hxy : x.1 ≤ y.1) (hyz : y.1 ≤ z.1) :
    grothComp p x y z = (eqToHom (grothHom_of_le hxy) ⊗ₘ eqToHom (grothHom_of_le hyz)) ≫
        compCore (grothComp_eq hxy hyz) x.2 y.2 z.2 ≫
          eqToHom (grothHom_of_le (hxy.trans hyz)).symm := by
  simp only [grothComp, hxy, hyz, dite_true]

/-- A Hom object of `Groth(p)` against the order, tensored with anything, is initial. -/
def grothHomTensorIsInitial {x y z : GrothObj p} (h : ¬ (x.1 ≤ y.1 ∧ y.1 ≤ z.1)) :
    IsInitial (grothHom p x y ⊗ grothHom p y z) := by
  by_cases hxy : x.1 ≤ y.1
  · exact (grothHomIsInitial fun hyz ↦ h ⟨hxy, hyz⟩).isInitialObj (tensorLeft _) _
  · exact (grothHomIsInitial hxy).isInitialObj (tensorRight _) _

instance grothEnrichedCategory : EnrichedCategory V (GrothObj p) where
  Hom := grothHom p
  id := grothId p
  comp := grothComp p
  id_comp x y := by
    by_cases h : x.1 ≤ y.1
    · rw [grothComp_of_le le_rfl h]
      exact conj_id_comp _ _ _ _ (idCore_compCore _ _ _ _)
    · exact (grothHomIsInitial h).hom_ext _ _
  comp_id x y := by
    by_cases h : x.1 ≤ y.1
    · rw [grothComp_of_le h le_rfl]
      exact conj_comp_id _ _ _ _ (compCore_idCore _ _ _ _)
    · exact (grothHomIsInitial h).hom_ext _ _
  assoc x y z t := by
    by_cases hxy : x.1 ≤ y.1
    · by_cases hyz : y.1 ≤ z.1
      · by_cases hzt : z.1 ≤ t.1
        · rw [grothComp_of_le hxy hyz, grothComp_of_le (hxy.trans hyz) hzt,
            grothComp_of_le hyz hzt, grothComp_of_le hxy (hyz.trans hzt)]
          exact conj_assoc (grothHom_of_le hxy) (grothHom_of_le hyz) (grothHom_of_le hzt)
            (grothHom_of_le (hxy.trans hyz)) (grothHom_of_le (hyz.trans hzt))
            (grothHom_of_le ((hxy.trans hyz).trans hzt)) _ _ _ _
            (compCore_assoc _ _ _ _ _ _ _ _)
        · exact (((grothHomIsInitial hzt).isInitialObj (tensorLeft _) _).isInitialObj
            (tensorLeft _) _).hom_ext _ _
      · exact (((grothHomIsInitial hyz).isInitialObj (tensorRight _) _).isInitialObj
          (tensorLeft _) _).hom_ext _ _
    · exact ((grothHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _

variable (p) in
/-- HTT Definition A.3.5.11: the Grothendieck construction `Groth(p)`. -/
def groth : EnrichedCat.{w,u,w} V := EnrichedCat.of V (GrothObj p)

variable (p) in
/-- HTT Definition A.3.5.11: `Groth(p)` is `A`-filtered by `r(a, C) = a`. -/
def grothFiltration : EnrichedFiltration A (groth p) where
  rank x := (show GrothObj p from x).1
  isInitial_hom _ _ h := ⟨grothHomIsInitial h⟩

section Projection

/-- The object `(b, p_{a b} C)` of `Groth(p)` for `(a, C)` and `a ≤ b`. -/
def grothPush (x : GrothObj p) {b : A} (h : x.1 ≤ b) : GrothObj p :=
  ⟨b, (p.map (homOfLE h)).obj x.2⟩

/-- The point of `Map((a, C), (b, p_{a b} C))` corresponding to the identity. -/
def grothPushMap (x : GrothObj p) {b : A} (h : x.1 ≤ b) : 𝟙_ V ⟶ grothHom p x (grothPush x h) :=
  eId V _ ≫ eqToHom (grothHom_of_le (x := x) (y := grothPush x h) h).symm

/-- The index set of `W(p)`: pairs of an object `(a, C)` and some `b ≥ a`. -/
def GrothWIndex (p : A ⥤ EnrichedCat.{w,u,w} V) : Type w := {q : GrothObj p × A // q.1.1 ≤ q.2}

variable (p) in
/-- HTT Definition A.3.5.11: the family `W(p)` of the morphisms `(a, C) ⟶ (b, p_{a b} C)`
corresponding to the identity of `p_{a b} C`. -/
def grothW (q : GrothWIndex p) : walkingArrow (𝟙_ V) ⟶ groth p :=
  WalkingArrow.desc (𝟙_ V) (C := GrothObj p) q.1.1 (grothPush q.1.1 q.2) (grothPushMap q.1.1 q.2)

variable (a : A)

/-- The underlying object of `Groth(p)` of an object of `Groth(p)≤a`. -/
def grothStagePt (x : (grothFiltration p).StageObj a) : GrothObj p := x.1

/-- The value of `π_a` on objects: `(b, C) ↦ p_{b a} C`. -/
def grothProjObj (x : (grothFiltration p).StageObj a) : p.obj a :=
  (p.map (homOfLE x.2)).obj (grothStagePt a x).2

open Classical in
/-- The value of `π_a` on Hom objects. -/
def grothProjMap (x y : (grothFiltration p).StageObj a) :
    grothHom p (grothStagePt a x) (grothStagePt a y) ⟶ (grothProjObj a x ⟶[V] grothProjObj a y) :=
  if h : (grothStagePt a x).1 ≤ (grothStagePt a y).1 then
    eqToHom (grothHom_of_le h) ≫ mapCore (grothComp_eq h y.2) _ _
  else (grothHomIsInitial h).to _

theorem grothProjMap_of_le (x y : (grothFiltration p).StageObj a)
    (h : (grothStagePt a x).1 ≤ (grothStagePt a y).1) :
    grothProjMap a x y = eqToHom (grothHom_of_le h) ≫ mapCore (grothComp_eq h y.2) _ _ := by
  unfold grothProjMap
  exact dite_eq_left h

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem grothProj_map_id_aux (x : GrothObj p) (h : x.1 ≤ a) :
    grothId p x ≫ eqToHom (grothHom_of_le le_rfl) ≫ mapCore (grothComp_eq le_rfl h) x.2 x.2 =
      eId V ((p.map (homOfLE h)).obj x.2) := by
  rw [grothId, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    idCore_mapCore]
  erw [eqToHom_refl]
  exact Category.comp_id _

theorem grothProj_map_comp_aux (x y z : GrothObj p) (hxy : x.1 ≤ y.1) (hyz : y.1 ≤ z.1)
    (hy : y.1 ≤ a) (hz : z.1 ≤ a) :
    grothComp p x y z ≫ eqToHom (grothHom_of_le (hxy.trans hyz)) ≫
        mapCore (grothComp_eq (hxy.trans hyz) hz) x.2 z.2 =
      ((eqToHom (grothHom_of_le hxy) ≫ mapCore (grothComp_eq hxy hy) x.2 y.2) ⊗ₘ
        (eqToHom (grothHom_of_le hyz) ≫ mapCore (grothComp_eq hyz hz) y.2 z.2)) ≫
          eComp V _ _ _ := by
  rw [grothComp_of_le hxy hyz]
  exact conj_map _ _ _ _ _ _ _ _ (compCore_mapCore (grothComp_eq hxy hyz)
    (grothComp_eq (hxy.trans hyz) hz) (grothComp_eq hxy hy) (grothComp_eq hyz hz) x.2 y.2 z.2)

variable (p) in
/-- HTT Definition A.3.5.11: the functor `π_a : Groth(p)≤a ⟶ C_a`, `(b, C) ↦ p_{b a} C`. -/
def grothProj : (grothFiltration p).stage a ⟶ p.obj a :=
  show EnrichedFunctor V ((grothFiltration p).StageObj a) (p.obj a) from
  { obj := grothProjObj a
    map := grothProjMap a
    map_id x := by
      refine (congrArg (grothId p (grothStagePt a x) ≫ ·)
        (grothProjMap_of_le a x x le_rfl)).trans ?_
      exact grothProj_map_id_aux a (grothStagePt a x) x.2
    map_comp x y z := by
      by_cases hxy : (grothStagePt a x).1 ≤ (grothStagePt a y).1
      · by_cases hyz : (grothStagePt a y).1 ≤ (grothStagePt a z).1
        · show grothComp p (grothStagePt a x) (grothStagePt a y) (grothStagePt a z) ≫ grothProjMap a x z =
            (grothProjMap a x y ⊗ₘ grothProjMap a y z) ≫
              eComp V (grothProjObj a x) (grothProjObj a y) (grothProjObj a z)
          rw [grothProjMap_of_le a x z (hxy.trans hyz), grothProjMap_of_le a x y hxy,
            grothProjMap_of_le a y z hyz]
          exact grothProj_map_comp_aux a _ _ _ hxy hyz y.2 z.2
        · exact ((grothHomIsInitial hyz).isInitialObj (tensorLeft _) _).hom_ext _ _
      · exact ((grothHomIsInitial hxy).isInitialObj (tensorRight _) _).hom_ext _ _ }

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem grothPushMap_proj_aux (x : GrothObj p) {b : A} (hxb : x.1 ≤ b) (hb : b ≤ a) :
    grothPushMap x hxb ≫ eqToHom (grothHom_of_le (x := x) (y := grothPush x hxb) hxb) ≫
        mapCore (grothComp_eq hxb hb) x.2 ((p.map (homOfLE hxb)).obj x.2) =
      eId V ((p.map (homOfLE hb)).obj ((p.map (homOfLE hxb)).obj x.2)) ≫
        eqToHom (by rw [← grothComp_eq hxb hb]; rfl) :=
  (conj_cancel _ _ _).trans (eId_mapCore _ _)

/-- The object `π_a(b, C) = p_{b a} C` of `C_a` for an element of `W(p)_a` with target
`(b, C)`. -/
def grothWTarget (w : {q : GrothWIndex p // (grothFiltration p).MemStage (grothW p) a q}) :
    p.obj a :=
  (grothProj p a).obj (((grothFiltration p).stageFamily (grothW p) a w).obj EnrichedFiltration.arrowTarget)

/-- HTT Definition A.3.5.11: `π_a` carries each element of `W(p)_a` to an identity. -/
theorem grothW_proj (w : {q : GrothWIndex p // (grothFiltration p).MemStage (grothW p) a q}) :
    (grothFiltration p).stageFamily (grothW p) a w ≫ grothProj p a =
      identityEdge (grothWTarget a w) := by
  obtain ⟨⟨⟨x, b⟩, hxb⟩, hw⟩ := w
  have hb : b ≤ a := hw EnrichedFiltration.arrowTarget
  refine WalkingArrow.ext (𝟙_ V) ?_ rfl ?_
  · exact congrArg (fun F : p.obj x.1 ⟶ p.obj a ↦ F.obj x.2) (grothComp_eq hxb hb).symm
  · exact (congrArg (· ≫ eqToHom _) ((congrArg (grothPushMap x hxb ≫ ·)
      (grothProjMap_of_le a ⟨x, hxb.trans hb⟩ ⟨grothPush x hxb, hb⟩ hxb)).trans
        (grothPushMap_proj_aux a x hxb hb))).trans (comp_eqToHom_eqToHom_self _ _ _)

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem grothSection_hom_eq (c d : p.obj a) :
    (c ⟶[V] d) = grothHom p ⟨a, c⟩ ⟨a, d⟩ :=
  ((grothHom_of_le (x := ⟨a, c⟩) (y := ⟨a, d⟩) le_rfl).trans
    (congrArg (fun F : p.obj a ⟶ p.obj a ↦ F.obj c ⟶[V] d) (grothId_eq a).symm)).symm

omit [HasInitial V] [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem grothId_obj (c : p.obj a) : (p.map (homOfLE (le_refl a))).obj c = c :=
  congrArg (fun F : p.obj a ⟶ p.obj a ↦ F.obj c) (grothId_eq a).symm

variable (p) in
/-- The section `C_a ⟶ Groth(p)≤a`, `C ↦ (a, C)`, of `π_a`. -/
def grothSection : p.obj a ⟶ (grothFiltration p).stage a :=
  show EnrichedFunctor V (p.obj a) ((grothFiltration p).StageObj a) from
  { obj c := ⟨(⟨a, c⟩ : GrothObj p), le_rfl⟩
    map c d := eqToHom (grothSection_hom_eq a c d)
    map_id c := (congrArg (eId V c ≫ ·) (eqToHom_trans _ _).symm).trans
      (Category.assoc _ _ _).symm
    map_comp c d k := (section_comp_aux (grothId_eq a) (grothComp_eq le_rfl le_rfl) c d k
      (grothSection_hom_eq a c d) (grothSection_hom_eq a d k) (grothSection_hom_eq a c k)
      (grothHom_of_le (x := ⟨a, c⟩) (y := ⟨a, d⟩) le_rfl)
      (grothHom_of_le (x := ⟨a, d⟩) (y := ⟨a, k⟩) le_rfl)
      (grothHom_of_le (x := ⟨a, c⟩) (y := ⟨a, k⟩) le_rfl)).trans
        (congrArg ((eqToHom _ ⊗ₘ eqToHom _) ≫ ·)
          (grothComp_of_le (x := ⟨a, c⟩) (y := ⟨a, d⟩) (z := ⟨a, k⟩) le_rfl le_rfl).symm) }

/-- `π_a` is a retraction of the section `C ↦ (a, C)`. -/
theorem grothSection_grothProj : grothSection p a ≫ grothProj p a = 𝟙 (p.obj a) := by
  refine EnrichedFunctor.ext _ (fun c ↦ ?_) fun c d ↦ ?_
  · exact grothId_obj a c
  · refine Eq.trans ?_ (section_proj_aux (grothId_eq a) (grothComp_eq le_rfl le_rfl) c d
      (grothSection_hom_eq a c d) (grothHom_of_le (x := ⟨a, c⟩) (y := ⟨a, d⟩) le_rfl)
      (congrArg₂ (fun u v : p.obj a ↦ (u ⟶[V] v)) (grothId_obj a c) (grothId_obj a d)))
    exact congrArg (· ≫ eqToHom _) (congrArg (eqToHom _ ≫ ·)
      (grothProjMap_of_le a ⟨⟨a, c⟩, le_rfl⟩ ⟨⟨a, d⟩, le_rfl⟩ le_rfl))

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)] in
theorem grothProjMap_naturality_aux (x y : GrothObj p) (hxy : x.1 ≤ y.1) (hy : y.1 ≤ a)
    {b : A} (h : a ≤ b)
    (H : ((p.map (homOfLE (hxy.trans (hy.trans h)))).obj x.2 ⟶[V]
      (p.map (homOfLE (hy.trans h))).obj y.2) =
        ((p.map (homOfLE h)).obj ((p.map (homOfLE (hxy.trans hy))).obj x.2) ⟶[V]
          (p.map (homOfLE h)).obj ((p.map (homOfLE hy)).obj y.2))) :
    (eqToHom (grothHom_of_le hxy) ≫ mapCore (grothComp_eq hxy (hy.trans h)) x.2 y.2) ≫
        eqToHom H =
      (eqToHom (grothHom_of_le hxy) ≫ mapCore (grothComp_eq hxy hy) x.2 y.2) ≫
        (p.map (homOfLE h)).map _ _ :=
  (Category.assoc _ _ _).trans ((congrArg (eqToHom _ ≫ ·)
    (mapCore_comp _ _ (grothComp_eq hy h) (grothComp_eq (hxy.trans hy) h) _ _ H)).trans
      (Category.assoc _ _ _).symm)

/-- The functors `π_a` are natural in `a`. -/
theorem stageInclusion_grothProj {a b : A} (h : a ≤ b) :
    (grothFiltration p).stageInclusion h ≫ grothProj p b =
      grothProj p a ≫ p.map (homOfLE h) := by
  refine EnrichedFunctor.ext _ (fun x ↦ ?_) fun x y ↦ ?_
  · exact congrArg (fun F : p.obj (grothStagePt a x).1 ⟶ p.obj b ↦ F.obj (grothStagePt a x).2)
      (grothComp_eq x.2 h).symm
  · by_cases hxy : (grothStagePt a x).1 ≤ (grothStagePt a y).1
    · refine Eq.trans ?_ ((congrArg (· ≫ (p.map (homOfLE h)).map _ _)
        (grothProjMap_of_le a x y hxy).symm))
      refine Eq.trans ?_ (grothProjMap_naturality_aux a _ _ hxy y.2 h
        (congrArg₂ (fun u v : p.obj b ↦ (u ⟶[V] v))
          (congrArg (fun F : p.obj (grothStagePt a x).1 ⟶ p.obj b ↦ F.obj (grothStagePt a x).2)
            (grothComp_eq (hxy.trans y.2) h).symm)
          (congrArg (fun F : p.obj (grothStagePt a y).1 ⟶ p.obj b ↦ F.obj (grothStagePt a y).2)
            (grothComp_eq y.2 h).symm)))
      exact congrArg (· ≫ eqToHom _) ((Category.id_comp _).trans
        (grothProjMap_of_le b ⟨x.1, x.2.trans h⟩ ⟨y.1, y.2.trans h⟩ hxy))
    · exact (grothHomIsInitial hxy).hom_ext _ _

end Projection

section Localized

variable [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)]
  {E : EnrichedCat.{w,u,w} V} {i : walkingArrow (𝟙_ V) ⟶ E}
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)

variable (p) in
/-- HTT Definition A.3.5.11: the extension `π̄_a : Groth(p)≤a[W(p)_a⁻¹] ⟶ C_a` of `π_a`. -/
def grothProjLocalized (a : A) :
    (grothFiltration p).localizedStage i (grothW p) a ⟶ p.obj a :=
  retractionLocalization e he (grothProj p a) (grothWTarget a) (grothW_proj a)

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_grothProjLocalized (a : A) :
    toEnrichedLocalization i _ ≫ grothProjLocalized p e he a = grothProj p a :=
  toEnrichedLocalization_retractionLocalization _ _ _ _ _

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] [HasPushouts (EnrichedCat.{w,u,w} V)] in
theorem grothWTarget_mono {a b : A} (h : a ≤ b)
    (w : {q : GrothWIndex p // (grothFiltration p).MemStage (grothW p) a q}) :
    grothWTarget b ⟨w.1, w.2.mono h⟩ = (p.map (homOfLE h)).obj (grothWTarget a w) :=
  congrArg (fun F : p.obj w.1.1.2 ⟶ p.obj b ↦ F.obj ((p.map (homOfLE w.1.2)).obj w.1.1.1.2))
    (grothComp_eq (w.2 EnrichedFiltration.arrowTarget) h).symm

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
@[reassoc]
theorem enrichedLocalizationCell_grothProjLocalized (a : A)
    (w : {q : GrothWIndex p // (grothFiltration p).MemStage (grothW p) a q}) :
    enrichedLocalizationCell i _ w ≫ grothProjLocalized p e he a =
      e ≫ walkingIsomorphismToPoint V ≫ selectObject V (grothWTarget a w) := by
  unfold grothProjLocalized retractionLocalization
  exact enrichedLocalizationCell_desc _ _ _ w

omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- The maps `π̄_a` are natural in `a`. -/
theorem localizedStageMap_grothProjLocalized {a b : A} (h : a ≤ b) :
    (grothFiltration p).localizedStageMap i (grothW p) h ≫ grothProjLocalized p e he b =
      grothProjLocalized p e he a ≫ p.map (homOfLE h) :=
  enrichedLocalization_hom_ext
    (by
      rw [EnrichedFiltration.toEnrichedLocalization_localizedStageMap_assoc,
        toEnrichedLocalization_grothProjLocalized, toEnrichedLocalization_grothProjLocalized_assoc,
        stageInclusion_grothProj])
    fun w ↦ by
      rw [EnrichedFiltration.enrichedLocalizationCell_localizedStageMap_assoc,
        enrichedLocalizationCell_grothProjLocalized, enrichedLocalizationCell_grothProjLocalized_assoc,
        grothendieck_selectObject_comp, grothWTarget_mono]

variable (p i) in
/-- HTT Definition A.3.5.11: the maps `π̄_a` form a map of diagrams `χ(p) ⟶ p`. -/
def grothProjTrans : (grothFiltration p).localizedStageFunctor i (grothW p) ⟶ p where
  app a := grothProjLocalized p e he a
  naturality _ _ f := localizedStageMap_grothProjLocalized e he f.le

end Localized

section Criterion

variable [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [(weakEquivalences V).IsMonoidal] [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)]
  [HasPushouts (EnrichedCat.{w,u,w} V)]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInvert : EnrichedInvertibility (V := V))
  {E : EnrichedCat.{w,u,w} V} (i : walkingArrow (𝟙_ V) ⟶ E)
  (e : E ⟶ walkingIsomorphism V) (he : i ≫ e = walkingArrowToIsomorphism V)
  [Cofibration i] [WeakEquivalence e] [IsCofibrant (walkingArrow.{w} (𝟙_ V))]

include hW hProper hInvert in
omit [HasCoproducts.{w} (EnrichedCat.{w,u,w} V)] in
/-- The reduction of HTT Lemma A.3.5.12 to the criterion of HTT Lemma A.3.5.6, applied to the
retraction `π_a` of the section `C ↦ (a, C)`. The map `π̄_a` is a weak equivalence if and
only if every functor `g` out of `Groth(p)≤a` that inverts `W(p)_a` in the homotopy category
has the same class in `hCat_S` as `g ∘ s_a ∘ π_a`. -/
theorem weakEquivalence_grothProjLocalized_iff (a : A) :
    WeakEquivalence (grothProjLocalized p e he a) ↔
      ∀ ⦃B : EnrichedCat.{w,u,w} V⦄ (g : (grothFiltration p).stage a ⟶ B),
        (∀ w, IsIso (localizedClassifiedEdge
          ((grothFiltration p).stageFamily (grothW p) a w ≫ g))) →
          (toHoEnrichedCat V).map (grothProj p a ≫ grothSection p a ≫ g) =
            (toHoEnrichedCat V).map g :=
  weakEquivalence_retractionLocalization_iff hW hProper hInvert i e he _ (grothProj p a)
    (grothWTarget a) (grothW_proj a) (grothSection p a) (grothSection_grothProj a)

end Criterion


end Grothendieck

end

end HigherToposTheory.EnrichedModel
