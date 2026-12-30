module

public import Mathlib.CategoryTheory.Presentable.Basic
public import Mathlib.CategoryTheory.Sites.Limits

import Mathlib.CategoryTheory.Sites.Equivalence

/-!
# Preservation of cardinal-filtered colimits of Type-valued site sheaves (HTT 6.4.1.2 input)

Formalizes the ordinary-site cardinal-filtered colimit input toward the `n = 1` case of
[HTT Remark 6.4.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=657) (April 9, 2017,
printed p. 639) and the sheafification accessibility bound (Hub `#4089`):

1. **Varying-evaluation `κ`-filtered colimit lifting and simultaneous equalization
   (`lift_varying_type_colimit_family`, `equalize_varying_type_colimit_family_iff`)**:
   - Across any `< κ`-indexed family of `Type w`-valued colimit cocones over the same `κ`-filtered
     category `K` (with possibly distinct evaluation diagrams at every index), any family of
     elements in the colimit points lifts to a single stage `k₀ : K`, and any `< κ`-indexed family
     of equalities in those colimit points holds simultaneously after a single forward morphism
     `g : k₀ ⟶ m` in `K`.
2. **Site cardinal bounds (`hasCardinalLT_arrow_iff_sigma_hom`,
   `hasCardinalLT_arrow_iff_ob_and_sigma_hom`, `hasCardinalLT_presieveIndex`,
   `hasCardinalLT_compatibilityIndex`)**:
   - Identifies `HasCardinalLT (Arrow C) κ` with the object and total-morphism bounds
     `HasCardinalLT C κ ∧ HasCardinalLT (Σ x y : C, (x ⟶ y)) κ` (and with
     `HasCardinalLT C κ ∧ ∀ x y : C, HasCardinalLT (x ⟶ y) κ` for regular `κ`), and shows that
     both the covering-arrow index type and the matching-family compatibility index type of any
     presieve on `C` have cardinality `< κ`.
3. **Pointwise `κ`-filtered presheaf colimits of `Type w`-valued sheaves are sheaves
   (`isSheafFor_of_pointwise_isColimit`, `isSheaf_of_pointwise_isColimit`,
   `isSheaf_of_isColimit`)**:
   - For any site `(C, J)` with `HasCardinalLT (Arrow C) κ` and any `κ`-filtered diagram
     `F : K ⥤ Sheaf J (Type w)`, every pointwise colimit cocone of `F ⋙ sheafToPresheaf J (Type w)`
     has a `J`-sheaf as its cocone point (without replacing `F` by monomorphic transitions or `J` by
     a finite-cover topology).
4. **Colimit creation, preservation, accessibility of `sheafToPresheaf J (Type w)`, and
   preservation by `sheafification J (Type w)` (`createsColimit_sheafToPresheaf`,
   `preservesColimitsOfShape_sheafToPresheaf`, `isCardinalAccessible_sheafToPresheaf`,
   `exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf`,
   `isAccessible_sheafToPresheaf`, `hasSheafify_type_of_small_arrow`,
   `preservesColimitsOfShape_sheafification`, `isCardinalAccessible_sheafification`,
   `isAccessible_sheafification`)**:
   - Deduces that `sheafToPresheaf J (Type w)` creates and preserves `w`-small `κ`-filtered
     colimits and is `κ`-accessible (hence `IsAccessible.{w}` for every `w`-small site by choosing
     an explicit regular cardinal bound), and that Mathlib's actual sheafification localization
     endofunctor `sheafification J (Type w) = presheafToSheaf J (Type w) ⋙ sheafToPresheaf J (Type w)`
     exists without postulating a reflector and likewise preserves `κ`-filtered colimits and is
     `κ`-accessible. Includes finite-site specializations to ordinary (`ℵ₀`-filtered) diagrams.
-/

@[expose] public section

open CategoryTheory ConcreteCategory Limits Opposite

universe s z z' w' w v u

namespace HigherToposTheory.OrdinarySheafCardinalFilteredColimits

noncomputable section

/-! ### Section 1: Varying-Evaluation `κ`-Filtered Type Colimit Lifting and Equalization -/

/-- Across a `< κ`-indexed family of `Type w`-valued colimit cocones over a common `κ`-filtered
index category `K`, any family of elements in the varying colimit points lifts to a single common
stage `k : K`. -/
theorem lift_varying_type_colimit_family
    {K : Type z} [Category.{z'} K] {κ : Cardinal.{w'}} [Fact κ.IsRegular]
    [IsCardinalFiltered K κ] {ι : Type s} (hι : HasCardinalLT ι κ)
    (D : ι → (K ⥤ Type w)) (t : ∀ i, Cocone (D i)) (ht : ∀ i, IsColimit (t i))
    (x : ∀ i, (t i).pt) :
    ∃ (k : K) (y : ∀ i, (D i).obj k), ∀ i, (t i).ι.app k (y i) = x i := by
  choose k₀ y₀ hy₀ using fun i ↦ Types.jointly_surjective_of_isColimit (ht i) (x i)
  refine ⟨IsCardinalFiltered.max k₀ hι,
    fun i ↦ (D i).map (IsCardinalFiltered.toMax k₀ hι i) (y₀ i), fun i ↦ ?_⟩
  rw [← hy₀ i]
  exact congr_hom ((t i).w (IsCardinalFiltered.toMax k₀ hι i)) (y₀ i)

/-- Across a `< κ`-indexed family of `Type w`-valued colimit cocones over a common `κ`-filtered
index category `K`, a family of stage-`k₀` pairs `(x i, y i)` becomes equal in each respective
colimit point if and only if there exists a single forward morphism `g : k₀ ⟶ m` in `K` equalizing
every pair simultaneously. -/
theorem equalize_varying_type_colimit_family_iff
    {K : Type z} [Category.{z'} K] {κ : Cardinal.{w'}} [Fact κ.IsRegular]
    [IsCardinalFiltered K κ] {ι : Type s} (hι : HasCardinalLT ι κ)
    (D : ι → (K ⥤ Type w)) (t : ∀ i, Cocone (D i)) (ht : ∀ i, IsColimit (t i))
    (k₀ : K) (x y : ∀ i, (D i).obj k₀) :
    (∀ i, (t i).ι.app k₀ (x i) = (t i).ι.app k₀ (y i)) ↔
      ∃ (m : K) (g : k₀ ⟶ m), ∀ i, (D i).map g (x i) = (D i).map g (y i) := by
  have : IsFiltered K := isFiltered_of_isCardinalFiltered K κ
  constructor
  · intro hEq
    choose k₁ f₁ hf₁ using fun i ↦
      (Types.FilteredColimit.isColimit_eq_iff' (ht i) (x i) (y i)).1 (hEq i)
    obtain ⟨m, a, g, hg⟩ := IsCardinalFiltered.wideSpan f₁ hι
    refine ⟨m, g, fun i ↦ ?_⟩
    rw [← hg i, Functor.map_comp, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hf₁ i]
  · rintro ⟨m, g, hgm⟩ i
    exact (Types.FilteredColimit.isColimit_eq_iff' (ht i) (x i) (y i)).2 ⟨m, g, hgm i⟩

/-- Finite-index (`ℵ₀`-filtered) specialization of `lift_varying_type_colimit_family`. -/
theorem lift_finite_varying_type_colimit_family
    {K : Type z} [Category.{z'} K] [IsFiltered K] {ι : Type s} [Finite ι]
    (D : ι → (K ⥤ Type w)) (t : ∀ i, Cocone (D i)) (ht : ∀ i, IsColimit (t i))
    (x : ∀ i, (t i).pt) :
    ∃ (k : K) (y : ∀ i, (D i).obj k), ∀ i, (t i).ι.app k (y i) = x i := by
  let : Fact Cardinal.aleph0.{s}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{s} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hι : HasCardinalLT ι Cardinal.aleph0.{s} := (hasCardinalLT_aleph0_iff ι).2 ‹_›
  exact lift_varying_type_colimit_family hι D t ht x

/-- Finite-index (`ℵ₀`-filtered) specialization of `equalize_varying_type_colimit_family_iff`. -/
theorem equalize_finite_varying_type_colimit_family_iff
    {K : Type z} [Category.{z'} K] [IsFiltered K] {ι : Type s} [Finite ι]
    (D : ι → (K ⥤ Type w)) (t : ∀ i, Cocone (D i)) (ht : ∀ i, IsColimit (t i))
    (k₀ : K) (x y : ∀ i, (D i).obj k₀) :
    (∀ i, (t i).ι.app k₀ (x i) = (t i).ι.app k₀ (y i)) ↔
      ∃ (m : K) (g : k₀ ⟶ m), ∀ i, (D i).map g (x i) = (D i).map g (y i) := by
  let : Fact Cardinal.aleph0.{s}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{s} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hι : HasCardinalLT ι Cardinal.aleph0.{s} := (hasCardinalLT_aleph0_iff ι).2 ‹_›
  exact equalize_varying_type_colimit_family_iff hι D t ht k₀ x y

/-! ### Section 2: Site Cardinal Bounds and Matching-Family Index Bounds -/

/-- Canonical equivalence between `Arrow C` and the total morphism sigma type
`Σ (x : C) (y : C), (x ⟶ y)`. -/
def arrowEquivSigmaHom (C : Type u) [Category.{v} C] :
    Arrow C ≃ Σ (x : C) (y : C), (x ⟶ y) where
  toFun a := ⟨a.left, a.right, a.hom⟩
  invFun s := Arrow.mk s.2.2
  left_inv a := by cases a; rfl
  right_inv _ := rfl

private theorem arrow_mk_inj {C : Type u} [Category.{v} C] {x y : C} {f₁ f₂ : x ⟶ y}
    (h : Arrow.mk f₁ = Arrow.mk f₂) : f₁ = f₂ := by
  cases h
  rfl

/-- `HasCardinalLT (Arrow C) κ` is equivalent to `HasCardinalLT (Σ x y : C, (x ⟶ y)) κ`. -/
theorem hasCardinalLT_arrow_iff_sigma_hom (C : Type u) [Category.{v} C] (κ : Cardinal.{w'}) :
    HasCardinalLT (Arrow C) κ ↔ HasCardinalLT (Σ (x : C) (y : C), (x ⟶ y)) κ :=
  hasCardinalLT_iff_of_equiv (arrowEquivSigmaHom C) κ

/-- `HasCardinalLT (Arrow C) κ` implies `HasCardinalLT C κ` via identity arrows. -/
theorem hasCardinalLT_ob_of_arrow {C : Type u} [Category.{v} C] {κ : Cardinal.{w'}}
    (hC : HasCardinalLT (Arrow C) κ) : HasCardinalLT C κ :=
  hC.of_injective (fun x : C ↦ Arrow.mk (𝟙 x)) fun _ _ h ↦ congrArg Comma.left h

/-- `HasCardinalLT (Arrow C) κ` is equivalent to the conjunction of the object bound
`HasCardinalLT C κ` and the total-morphism bound `HasCardinalLT (Σ x y : C, (x ⟶ y)) κ`. -/
theorem hasCardinalLT_arrow_iff_ob_and_sigma_hom (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w'}) :
    HasCardinalLT (Arrow C) κ ↔
      HasCardinalLT C κ ∧ HasCardinalLT (Σ (x : C) (y : C), (x ⟶ y)) κ :=
  ⟨fun h ↦ ⟨hasCardinalLT_ob_of_arrow h, (hasCardinalLT_arrow_iff_sigma_hom C κ).1 h⟩,
    fun h ↦ (hasCardinalLT_arrow_iff_sigma_hom C κ).2 h.2⟩

/-- For a regular cardinal `κ`, `HasCardinalLT (Arrow C) κ` is equivalent to `HasCardinalLT C κ`
together with `∀ x y : C, HasCardinalLT (x ⟶ y) κ`. -/
theorem hasCardinalLT_arrow_iff_ob_and_forall_hom (C : Type u) [Category.{v} C]
    (κ : Cardinal.{w'}) [Fact κ.IsRegular] :
    HasCardinalLT (Arrow C) κ ↔
      HasCardinalLT C κ ∧ ∀ x y : C, HasCardinalLT (x ⟶ y) κ := by
  constructor
  · intro h
    refine ⟨hasCardinalLT_ob_of_arrow h, fun x y ↦ ?_⟩
    exact h.of_injective (fun f : x ⟶ y ↦ Arrow.mk f) fun _ _ hf ↦ arrow_mk_inj hf
  · rintro ⟨hOb, hHom⟩
    rw [hasCardinalLT_arrow_iff_sigma_hom]
    exact hasCardinalLT_sigma (fun x : C ↦ Σ y : C, (x ⟶ y)) κ hOb fun x ↦
      hasCardinalLT_sigma (fun y : C ↦ (x ⟶ y)) κ hOb (hHom x)

/-- Explicit lifted-cardinal criterion (`|Ob(C)| < κ` and `|∑_{x,y} Hom_C(x,y)| < κ` with universe
lifts) producing `HasCardinalLT (Arrow C) κ`. -/
theorem hasCardinalLT_arrow_of_lift_mk_lt {C : Type u} [Category.{v} C] {κ : Cardinal.{w'}}
    (_hOb : Cardinal.lift.{w'} (Cardinal.mk C) < Cardinal.lift.{u} κ)
    (hHom : Cardinal.lift.{w'} (Cardinal.mk (Σ (x : C) (y : C), (x ⟶ y))) <
      Cardinal.lift.{max u v} κ) :
    HasCardinalLT (Arrow C) κ :=
  (hasCardinalLT_arrow_iff_sigma_hom C κ).2 hHom

/-- The index type of covering arrows `(Y, f : Y ⟶ X, hf : R f)` for a presieve `R` on `X : C`. -/
abbrev PresieveIndex {C : Type u} [Category.{v} C] {X : C} (R : Presieve X) : Type (max u v) :=
  Σ (Y : C) (f : Y ⟶ X), PLift (R f)

/-- If `HasCardinalLT (Arrow C) κ`, every presieve index type `PresieveIndex R` has cardinality
`< κ`. -/
theorem hasCardinalLT_presieveIndex {C : Type u} [Category.{v} C] {κ : Cardinal.{w'}}
    (hC : HasCardinalLT (Arrow C) κ) {X : C} (R : Presieve X) :
    HasCardinalLT (PresieveIndex R) κ := by
  refine hC.of_injective (fun a : PresieveIndex R ↦ Arrow.mk a.2.1) ?_
  rintro ⟨Y₁, f₁, ⟨hf₁⟩⟩ ⟨Y₂, f₂, ⟨hf₂⟩⟩ hEq
  have hY : Y₁ = Y₂ := congrArg Comma.left hEq
  subst hY
  obtain rfl : f₁ = f₂ := arrow_mk_inj hEq
  rfl

/-- The index type of compatibility equations `(a₁, a₂, Z, g₁ : Z ⟶ Y₁, g₂ : Z ⟶ Y₂, g₁ ≫ f₁ = g₂ ≫ f₂)`
for a matching family on a presieve `R` on `X : C`. -/
structure CompatibilityIndex {C : Type u} [Category.{v} C] {X : C} (R : Presieve X) :
    Type (max u v) where
  fst : PresieveIndex R
  snd : PresieveIndex R
  source : C
  leftMap : source ⟶ fst.1
  rightMap : source ⟶ snd.1
  comm : leftMap ≫ fst.2.1 = rightMap ≫ snd.2.1

/-- For an infinite regular cardinal `κ` with `HasCardinalLT (Arrow C) κ`, the compatibility index
type `CompatibilityIndex R` of any presieve `R` has cardinality `< κ`. -/
theorem hasCardinalLT_compatibilityIndex {C : Type u} [Category.{v} C] {κ : Cardinal.{w'}}
    [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ) {X : C} (R : Presieve X) :
    HasCardinalLT (CompatibilityIndex R) κ := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have hIdx : HasCardinalLT (PresieveIndex R) κ := hasCardinalLT_presieveIndex hC R
  have hProd : HasCardinalLT
      ((PresieveIndex R × PresieveIndex R) × (Arrow C × Arrow C)) κ :=
    hasCardinalLT_prod hκ (hasCardinalLT_prod hκ hIdx hIdx) (hasCardinalLT_prod hκ hC hC)
  refine hProd.of_injective
    (fun c : CompatibilityIndex R ↦
      ((c.fst, c.snd), (Arrow.mk c.leftMap, Arrow.mk c.rightMap))) ?_
  rintro ⟨a₁, a₂, Z₁, g₁, g₂, hc₁⟩ ⟨b₁, b₂, Z₂, h₁, h₂, hc₂⟩ hEq
  have h12 : (a₁, a₂) = (b₁, b₂) := congrArg Prod.fst hEq
  have h34 : (Arrow.mk g₁, Arrow.mk g₂) = (Arrow.mk h₁, Arrow.mk h₂) := congrArg Prod.snd hEq
  obtain rfl : a₁ = b₁ := congrArg Prod.fst h12
  obtain rfl : a₂ = b₂ := congrArg Prod.snd h12
  have hg₁ : Arrow.mk g₁ = Arrow.mk h₁ := congrArg Prod.fst h34
  have hg₂ : Arrow.mk g₂ = Arrow.mk h₂ := congrArg Prod.snd h34
  have hZ : Z₁ = Z₂ := congrArg Comma.left hg₁
  subst hZ
  obtain rfl : g₁ = h₁ := arrow_mk_inj hg₁
  obtain rfl : g₂ = h₂ := arrow_mk_inj hg₂
  rfl

/-! ### Section 3: Pointwise `κ`-Filtered Presheaf Colimits of Type-Valued Sheaves Are Sheaves -/

/-- If `E` is a pointwise colimit cocone of a `κ`-filtered presheaf diagram `G : K ⥤ (Cᵒᵖ ⥤ Type w)`
and every stage `G.obj k` satisfies `Presieve.IsSheafFor _ R` for a presieve `R` on `X : C` (where
`HasCardinalLT (Arrow C) κ`), then `E.pt` also satisfies `Presieve.IsSheafFor E.pt R`. -/
theorem isSheafFor_of_pointwise_isColimit
    {C : Type u} [Category.{v} C] {κ : Cardinal.{w'}} [Fact κ.IsRegular]
    (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ]
    (G : K ⥤ Cᵒᵖ ⥤ Type w) (E : Cocone G)
    (hEval : ∀ Y : C, IsColimit (((evaluation Cᵒᵖ (Type w)).obj (op Y)).mapCocone E))
    {X : C} (R : Presieve X) (hStages : ∀ k : K, Presieve.IsSheafFor (G.obj k) R) :
    Presieve.IsSheafFor E.pt R := by
  have hκ : Cardinal.aleph0 ≤ κ := Cardinal.IsRegular.aleph0_le Fact.out
  have hIdx : HasCardinalLT (PresieveIndex R) κ := hasCardinalLT_presieveIndex hC R
  have hCompIdx : HasCardinalLT (CompatibilityIndex R) κ :=
    hasCardinalLT_compatibilityIndex hC R
  rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
  refine ⟨?_, ?_⟩
  · -- Separatedness (uniqueness of amalgamation, including the empty presieve)
    intro x t₁ t₂ ht₁ ht₂
    have hFin2 : HasCardinalLT (Fin 2) κ := hasCardinalLT_of_finite (Fin 2) κ hκ
    obtain ⟨k₀, u, hu⟩ := lift_varying_type_colimit_family hFin2
      (fun _ : Fin 2 ↦ G ⋙ (evaluation Cᵒᵖ (Type w)).obj (op X))
      (fun _ ↦ ((evaluation Cᵒᵖ (Type w)).obj (op X)).mapCocone E)
      (fun _ ↦ hEval X)
      ![t₁, t₂]
    have hu₀ : (E.ι.app k₀).app (op X) (u 0) = t₁ := hu 0
    have hu₁ : (E.ι.app k₀).app (op X) (u 1) = t₂ := hu 1
    have hEqAtColim : ∀ a : PresieveIndex R,
        (((evaluation Cᵒᵖ (Type w)).obj (op a.1)).mapCocone E).ι.app k₀
          ((G.obj k₀).map a.2.1.op (u 0)) =
        (((evaluation Cᵒᵖ (Type w)).obj (op a.1)).mapCocone E).ι.app k₀
          ((G.obj k₀).map a.2.1.op (u 1)) := by
      rintro ⟨Y, f, ⟨hf⟩⟩
      change (E.ι.app k₀).app (op Y) ((G.obj k₀).map f.op (u 0)) =
        (E.ι.app k₀).app (op Y) ((G.obj k₀).map f.op (u 1))
      rw [NatTrans.naturality_apply (E.ι.app k₀) f.op (u 0),
        NatTrans.naturality_apply (E.ι.app k₀) f.op (u 1)]
      dsimp only [Functor.const_obj_obj]
      rw [hu₀, hu₁, ht₁ f hf, ht₂ f hf]
    obtain ⟨m, g, hgm⟩ := (equalize_varying_type_colimit_family_iff hIdx
      (fun a : PresieveIndex R ↦ G ⋙ (evaluation Cᵒᵖ (Type w)).obj (op a.1))
      (fun a ↦ ((evaluation Cᵒᵖ (Type w)).obj (op a.1)).mapCocone E)
      (fun a ↦ hEval a.1) k₀
      (fun a ↦ (G.obj k₀).map a.2.1.op (u 0))
      (fun a ↦ (G.obj k₀).map a.2.1.op (u 1))).1 hEqAtColim
    have hStageEq : (G.map g).app (op X) (u 0) = (G.map g).app (op X) (u 1) := by
      refine (hStages m).isSeparatedFor.ext fun Y f hf ↦ ?_
      have hNat₀ := (G.map g).naturality_apply f.op (u 0)
      have hNat₁ := (G.map g).naturality_apply f.op (u 1)
      have hgY : (G.map g).app (op Y) ((G.obj k₀).map f.op (u 0)) =
          (G.map g).app (op Y) ((G.obj k₀).map f.op (u 1)) := hgm ⟨Y, f, ⟨hf⟩⟩
      exact hNat₀.symm.trans (hgY.trans hNat₁)
    have hιg : ∀ v : (G.obj k₀).obj (op X),
        (E.ι.app m).app (op X) ((G.map g).app (op X) v) = (E.ι.app k₀).app (op X) v :=
      fun v ↦ congr_hom (NatTrans.congr_app (E.w g) (op X)) v
    rw [← hu₀, ← hu₁, ← hιg (u 0), ← hιg (u 1), hStageEq]
  · -- Existence of amalgamation (gluing at one simultaneously equalized stage)
    intro x hx
    obtain ⟨k₀, y₀, hy₀⟩ := lift_varying_type_colimit_family hIdx
      (fun a : PresieveIndex R ↦ G ⋙ (evaluation Cᵒᵖ (Type w)).obj (op a.1))
      (fun a ↦ ((evaluation Cᵒᵖ (Type w)).obj (op a.1)).mapCocone E)
      (fun a ↦ hEval a.1)
      (fun a ↦ x a.2.1 a.2.2.down)
    have hCompatColim : ∀ c : CompatibilityIndex R,
        (((evaluation Cᵒᵖ (Type w)).obj (op c.source)).mapCocone E).ι.app k₀
          ((G.obj k₀).map c.leftMap.op (y₀ c.fst)) =
        (((evaluation Cᵒᵖ (Type w)).obj (op c.source)).mapCocone E).ι.app k₀
          ((G.obj k₀).map c.rightMap.op (y₀ c.snd)) := by
      intro c
      change (E.ι.app k₀).app (op c.source) ((G.obj k₀).map c.leftMap.op (y₀ c.fst)) =
        (E.ι.app k₀).app (op c.source) ((G.obj k₀).map c.rightMap.op (y₀ c.snd))
      rw [NatTrans.naturality_apply (E.ι.app k₀) c.leftMap.op (y₀ c.fst),
        NatTrans.naturality_apply (E.ι.app k₀) c.rightMap.op (y₀ c.snd)]
      dsimp only [Functor.const_obj_obj]
      have hy₁ : (E.ι.app k₀).app (op c.fst.1) (y₀ c.fst) = x c.fst.2.1 c.fst.2.2.down :=
        hy₀ c.fst
      have hy₂ : (E.ι.app k₀).app (op c.snd.1) (y₀ c.snd) = x c.snd.2.1 c.snd.2.2.down :=
        hy₀ c.snd
      rw [hy₁, hy₂]
      exact hx c.leftMap c.rightMap c.fst.2.2.down c.snd.2.2.down c.comm
    obtain ⟨m, g, hgm⟩ := (equalize_varying_type_colimit_family_iff hCompIdx
      (fun c : CompatibilityIndex R ↦ G ⋙ (evaluation Cᵒᵖ (Type w)).obj (op c.source))
      (fun c ↦ ((evaluation Cᵒᵖ (Type w)).obj (op c.source)).mapCocone E)
      (fun c ↦ hEval c.source) k₀
      (fun c ↦ (G.obj k₀).map c.leftMap.op (y₀ c.fst))
      (fun c ↦ (G.obj k₀).map c.rightMap.op (y₀ c.snd))).1 hCompatColim
    let xm : Presieve.FamilyOfElements (G.obj m) R :=
      fun Y f hf ↦ (G.map g).app (op Y) (y₀ ⟨Y, f, ⟨hf⟩⟩)
    have hxm : xm.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ hcomm
      dsimp only [xm]
      let c : CompatibilityIndex R :=
        { fst := ⟨Y₁, f₁, ⟨hf₁⟩⟩
          snd := ⟨Y₂, f₂, ⟨hf₂⟩⟩
          source := Z
          leftMap := g₁
          rightMap := g₂
          comm := hcomm }
      have h₁ := (G.map g).naturality_apply g₁.op (y₀ c.fst)
      have h₂ := (G.map g).naturality_apply g₂.op (y₀ c.snd)
      exact h₁.symm.trans ((hgm c).trans h₂)
    let tm : (G.obj m).obj (op X) := (hStages m).amalgamate xm hxm
    refine ⟨(E.ι.app m).app (op X) tm, fun Y f hf ↦ ?_⟩
    have hNat : E.pt.map f.op ((E.ι.app m).app (op X) tm) =
        (E.ι.app m).app (op Y) ((G.obj m).map f.op tm) :=
      ((E.ι.app m).naturality_apply f.op tm).symm
    rw [hNat, (hStages m).valid_glue hxm f hf]
    dsimp only [xm]
    exact (congr_hom (NatTrans.congr_app (E.w g) (op Y)) (y₀ ⟨Y, f, ⟨hf⟩⟩)).trans
      (hy₀ ⟨Y, f, ⟨hf⟩⟩)

/-- **Pointwise `κ`-filtered colimits of `Type w`-valued sheaves are sheaves.**
For any site `(C, J)` with `HasCardinalLT (Arrow C) κ`, any `κ`-filtered diagram
`F : K ⥤ Sheaf J (Type w)`, and any cocone `E : Cocone (F ⋙ sheafToPresheaf J (Type w))` whose
objectwise evaluations in `Type w` are colimit cocones, the presheaf `E.pt` is a `J`-sheaf. -/
theorem isSheaf_of_pointwise_isColimit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ]
    (F : K ⥤ Sheaf J (Type w)) (E : Cocone (F ⋙ sheafToPresheaf J (Type w)))
    (hEval : ∀ X : C, IsColimit (((evaluation Cᵒᵖ (Type w)).obj (op X)).mapCocone E)) :
    Presheaf.IsSheaf J E.pt := by
  rw [isSheaf_iff_isSheaf_of_type]
  intro X S hS
  exact isSheafFor_of_pointwise_isColimit hC (F ⋙ sheafToPresheaf J (Type w)) E hEval S.arrows
    fun k ↦ (F.obj k).2.isSheafFor S hS

/-- **Presheaf colimits of `κ`-filtered diagrams of `Type w`-valued sheaves are sheaves
(HTT Remark 6.4.1.2 ordinary-site input).**
Whenever `Type w` admits colimits of shape `K` (in particular for every `w`-small or essentially
`w`-small `κ`-filtered category `K`), the cocone point of every colimit cocone `E` of
`F ⋙ sheafToPresheaf J (Type w)` is already a `J`-sheaf. -/
theorem isSheaf_of_isColimit
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)]
    (F : K ⥤ Sheaf J (Type w)) (E : Cocone (F ⋙ sheafToPresheaf J (Type w)))
    (hE : IsColimit E) :
    Presheaf.IsSheaf J E.pt :=
  isSheaf_of_pointwise_isColimit hC F E fun X ↦
    isColimitOfPreserves ((evaluation Cᵒᵖ (Type w)).obj (op X)) hE

/-- Variant of `isSheaf_of_isColimit` stated directly in terms of the object and total-morphism
cardinal bounds `HasCardinalLT C κ` and `HasCardinalLT (Σ x y : C, (x ⟶ y)) κ`. -/
theorem isSheaf_of_isColimit_of_ob_and_hom_lt
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular]
    (hOb : HasCardinalLT C κ) (hHom : HasCardinalLT (Σ (x : C) (y : C), (x ⟶ y)) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)]
    (F : K ⥤ Sheaf J (Type w)) (E : Cocone (F ⋙ sheafToPresheaf J (Type w)))
    (hE : IsColimit E) :
    Presheaf.IsSheaf J E.pt :=
  isSheaf_of_isColimit ((hasCardinalLT_arrow_iff_ob_and_sigma_hom C κ).2 ⟨hOb, hHom⟩) F E hE

/-! ### Section 4: Colimit Creation, Accessibility of `sheafToPresheaf`, and `sheafification` -/

/-- Under `HasCardinalLT (Arrow C) κ`, the inclusion `sheafToPresheaf J (Type w)` creates the
colimit of any `κ`-filtered diagram `F : K ⥤ Sheaf J (Type w)` (when `[HasColimitsOfShape K (Type w)]`). -/
@[instance_reducible]
def createsColimit_sheafToPresheaf
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)]
    (F : K ⥤ Sheaf J (Type w)) :
    CreatesColimit F (sheafToPresheaf J (Type w)) :=
  Sheaf.createsColimitOfIsSheaf F fun c hc ↦ isSheaf_of_isColimit hC F c hc

/-- Under `HasCardinalLT (Arrow C) κ`, `sheafToPresheaf J (Type w)` creates colimits of any
`κ`-filtered shape `K` with `[HasColimitsOfShape K (Type w)]`. -/
@[instance_reducible]
def createsColimitsOfShape_sheafToPresheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    (K : Type z) [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)] :
    CreatesColimitsOfShape K (sheafToPresheaf J (Type w)) where
  CreatesColimit := createsColimit_sheafToPresheaf hC _

/-- Under `HasCardinalLT (Arrow C) κ`, `sheafToPresheaf J (Type w)` preserves colimits of any
`κ`-filtered shape `K` with `[HasColimitsOfShape K (Type w)]`. -/
theorem preservesColimitsOfShape_sheafToPresheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    (K : Type z) [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)] :
    PreservesColimitsOfShape K (sheafToPresheaf J (Type w)) := by
  let : CreatesColimitsOfShape K (sheafToPresheaf J (Type w)) :=
    createsColimitsOfShape_sheafToPresheaf J hC K
  exact preservesColimitOfShape_of_createsColimitsOfShape_and_hasColimitsOfShape
    (sheafToPresheaf J (Type w))

/-- Under `HasCardinalLT (Arrow C) κ`, `sheafToPresheaf J (Type w)` preserves the colimit of each
individual `κ`-filtered diagram `F : K ⥤ Sheaf J (Type w)`. -/
theorem preservesColimit_sheafToPresheaf
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)]
    (F : K ⥤ Sheaf J (Type w)) :
    PreservesColimit F (sheafToPresheaf J (Type w)) := by
  let : CreatesColimit F (sheafToPresheaf J (Type w)) := createsColimit_sheafToPresheaf hC F
  exact preservesColimit_of_createsColimit_and_hasColimit F (sheafToPresheaf J (Type w))

/-- Under `HasCardinalLT (Arrow C) κ`, a cocone `S : Cocone F` in `Sheaf J (Type w)` over a
`κ`-filtered diagram is a colimit cocone in `Sheaf J (Type w)` if and only if its underlying
presheaf cocone `(sheafToPresheaf J (Type w)).mapCocone S` is a colimit cocone in `Cᵒᵖ ⥤ Type w`. -/
theorem nonempty_isColimit_sheafToPresheaf_iff
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    {K : Type z} [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)]
    {F : K ⥤ Sheaf J (Type w)} (S : Cocone F) :
    Nonempty (IsColimit S) ↔ Nonempty (IsColimit ((sheafToPresheaf J (Type w)).mapCocone S)) := by
  let : CreatesColimit F (sheafToPresheaf J (Type w)) := createsColimit_sheafToPresheaf hC F
  have : PreservesColimit F (sheafToPresheaf J (Type w)) := preservesColimit_sheafToPresheaf hC F
  exact ⟨fun ⟨hS⟩ ↦ ⟨isColimitOfPreserves (sheafToPresheaf J (Type w)) hS⟩,
    fun ⟨hS⟩ ↦ ⟨isColimitOfReflects (sheafToPresheaf J (Type w)) hS⟩⟩

/-- **`κ`-accessibility of `sheafToPresheaf J (Type w)`.**
For any regular cardinal `κ : Cardinal.{w}` with `HasCardinalLT (Arrow C) κ`, the sheaf inclusion
`sheafToPresheaf J (Type w) : Sheaf J (Type w) ⥤ (Cᵒᵖ ⥤ Type w)` is `κ`-accessible. -/
theorem isCardinalAccessible_sheafToPresheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ) :
    (sheafToPresheaf J (Type w)).IsCardinalAccessible κ where
  preservesColimitOfShape K _ _ := preservesColimitsOfShape_sheafToPresheaf J hC K

/-- Variant of `isCardinalAccessible_sheafToPresheaf` under the explicit object and total-morphism
bounds `HasCardinalLT C κ` and `HasCardinalLT (Σ x y : C, (x ⟶ y)) κ`. -/
theorem isCardinalAccessible_sheafToPresheaf_of_ob_and_hom_lt
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (hOb : HasCardinalLT C κ) (hHom : HasCardinalLT (Σ (x : C) (y : C), (x ⟶ y)) κ) :
    (sheafToPresheaf J (Type w)).IsCardinalAccessible κ :=
  isCardinalAccessible_sheafToPresheaf J κ
    ((hasCardinalLT_arrow_iff_ob_and_sigma_hom C κ).2 ⟨hOb, hHom⟩)

/-- For any site `(C, J)` with `w`-small arrow type (`[Small.{w} (Arrow C)]`), there exists an
infinite regular cardinal `κ : Cardinal.{w}` bounding both `Ob(C)` and `∑_{x,y} Hom_C(x, y)` such
that `sheafToPresheaf J (Type w)` is `κ`-accessible. -/
theorem exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [Small.{w} (Arrow C)] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      HasCardinalLT C κ ∧
      HasCardinalLT (Σ (x : C) (y : C), (x ⟶ y)) κ ∧
      HasCardinalLT (Arrow C) κ ∧
      (sheafToPresheaf J (Type w)).IsCardinalAccessible κ := by
  obtain ⟨κ, hReg, hC⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow C)
  let : Fact κ.IsRegular := ⟨hReg⟩
  exact ⟨κ, ⟨hReg⟩, hasCardinalLT_ob_of_arrow hC,
    (hasCardinalLT_arrow_iff_sigma_hom C κ).1 hC, hC,
    isCardinalAccessible_sheafToPresheaf J κ hC⟩

/-- **Accessibility of `sheafToPresheaf J (Type w)`.**
Whenever `Arrow C` is `w`-small, `sheafToPresheaf J (Type w)` is accessible relative to universe
`w`. -/
theorem isAccessible_sheafToPresheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [Small.{w} (Arrow C)] :
    Functor.IsAccessible.{w} (sheafToPresheaf J (Type w)) := by
  obtain ⟨κ, hFact, -, -, -, hAcc⟩ :=
    exists_regular_cardinal_isCardinalAccessible_sheafToPresheaf.{w} J
  exact ⟨κ, hFact, hAcc⟩

/-- Whenever `C` is `w`-small on objects and `w`-locally small on morphisms (in particular for any
small category `C : Type u` at `w = u` or `max u w'`), `Arrow C` is `w`-small. -/
theorem small_arrow_of_small_and_locallySmall (C : Type u) [Category.{v} C]
    [Small.{w} C] [LocallySmall.{w} C] :
    Small.{w} (Arrow C) :=
  small_of_injective (f := arrowEquivSigmaHom C) (arrowEquivSigmaHom C).injective

/-- Assumption-free accessibility of `sheafToPresheaf J (Type u)` on any small site
`(C : Type u, [SmallCategory C], J)`. -/
theorem isAccessible_sheafToPresheaf_small
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    Functor.IsAccessible.{u} (sheafToPresheaf J (Type u)) := by
  have : Small.{u} (Arrow C) := inferInstance
  exact isAccessible_sheafToPresheaf.{u} J

/-- Universe-polymorphic accessibility of `sheafToPresheaf J (Type (max u w))` on any small site
`(C : Type u, [SmallCategory C], J)` at any lifted coefficient universe `max u w`. -/
theorem isAccessible_sheafToPresheaf_max
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    Functor.IsAccessible.{max u w} (sheafToPresheaf J (Type (max u w))) := by
  have : Small.{max u w} (Arrow C) := small_max.{w} (Arrow C)
  exact isAccessible_sheafToPresheaf.{max u w} J

/-! ### Section 5: Actual Ordinary Sheafification and Full Localization Endofunctor -/

/-- Whenever `Arrow C` is `w`-small (in particular whenever `HasCardinalLT (Arrow C) κ` holds for
some `κ : Cardinal.{w}`, or on any small site at `Type u` / `Type (max u w)`), Mathlib's actual
ordinary sheafification `HasSheafify J (Type w)` holds without postulating any external reflector. -/
theorem hasSheafify_type_of_small_arrow
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [Small.{w} (Arrow C)] :
    HasSheafify J (Type w) := by
  have : Small.{w} C := small_of_small_arrow.{w} C
  have : LocallySmall.{w} C := locallySmall_of_small_arrow.{w} C
  have : EssentiallySmall.{w} C := essentiallySmall_of_small_of_locallySmall C
  let J' : GrothendieckTopology (SmallModel.{w} C) :=
    (equivSmallModel.{w} C).inverse.inducedTopology J
  have : HasSheafify J' (Type w) := inferInstanceAs (HasSheafify J' (Type (max w w)))
  exact (equivSmallModel.{w} C).hasSheafify J J' (Type w)

/-- Mathlib's actual sheafification functor `presheafToSheaf J (Type w)` preserves colimits of
every shape `K` as a left adjoint to `sheafToPresheaf J (Type w)`. -/
theorem preservesColimitsOfShape_presheafToSheaf
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasWeakSheafify J (Type w)]
    (K : Type z) [Category.{z'} K] :
    PreservesColimitsOfShape K (presheafToSheaf J (Type w)) :=
  (sheafificationAdjunction J (Type w)).leftAdjoint_preservesColimits.preservesColimitsOfShape

/-- Under `HasCardinalLT (Arrow C) κ` and `[HasWeakSheafify J (Type w)]`, the full localization
endofunctor `sheafification J (Type w) = presheafToSheaf J (Type w) ⋙ sheafToPresheaf J (Type w)`
on `Cᵒᵖ ⥤ Type w` preserves colimits of any `κ`-filtered shape `K` with
`[HasColimitsOfShape K (Type w)]`. -/
theorem preservesColimitsOfShape_sheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {κ : Cardinal.{w'}} [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ)
    [HasWeakSheafify J (Type w)]
    (K : Type z) [Category.{z'} K] [IsCardinalFiltered K κ] [HasColimitsOfShape K (Type w)] :
    PreservesColimitsOfShape K (sheafification J (Type w)) := by
  have : PreservesColimitsOfShape K (presheafToSheaf J (Type w)) :=
    preservesColimitsOfShape_presheafToSheaf J K
  have : PreservesColimitsOfShape K (sheafToPresheaf J (Type w)) :=
    preservesColimitsOfShape_sheafToPresheaf J hC K
  exact Limits.comp_preservesColimitsOfShape (presheafToSheaf J (Type w))
    (sheafToPresheaf J (Type w))

/-- **`κ`-accessibility of the full sheafification endofunctor `sheafification J (Type w)`.**
When `κ : Cardinal.{w}` is regular and `HasCardinalLT (Arrow C) κ`, `HasSheafify J (Type w)` holds
automatically from `hC.small`, and `sheafification J (Type w)` is `κ`-accessible. -/
theorem isCardinalAccessible_sheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] (hC : HasCardinalLT (Arrow C) κ) :
    letI : HasSheafify J (Type w) :=
      @hasSheafify_type_of_small_arrow C _ J hC.small
    (sheafification J (Type w)).IsCardinalAccessible κ := by
  let : Small.{w} (Arrow C) := hC.small
  let : HasSheafify J (Type w) := hasSheafify_type_of_small_arrow.{w} J
  exact { preservesColimitOfShape := fun K _ _ ↦ preservesColimitsOfShape_sheafification J hC K }

/-- Under `[Small.{w} (Arrow C)]`, Mathlib's actual sheafification endofunctor
`sheafification J (Type w)` is accessible relative to universe `w`. -/
theorem isAccessible_sheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [Small.{w} (Arrow C)] :
    letI : HasSheafify J (Type w) := hasSheafify_type_of_small_arrow.{w} J
    Functor.IsAccessible.{w} (sheafification J (Type w)) := by
  let : HasSheafify J (Type w) := hasSheafify_type_of_small_arrow.{w} J
  obtain ⟨κ, hReg, hC⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Arrow C)
  let : Fact κ.IsRegular := ⟨hReg⟩
  have : (sheafification J (Type w)).IsCardinalAccessible κ :=
    isCardinalAccessible_sheafification J κ hC
  exact Functor.isAccessible_of_isCardinalAccessible (sheafification J (Type w)) κ

/-- Assumption-free accessibility of `sheafification J (Type u)` on any small site
`(C : Type u, [SmallCategory C], J)`. -/
theorem isAccessible_sheafification_small
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) :
    letI : Small.{u} (Arrow C) := inferInstance
    letI : HasSheafify J (Type u) := hasSheafify_type_of_small_arrow.{u} J
    Functor.IsAccessible.{u} (sheafification J (Type u)) := by
  let : Small.{u} (Arrow C) := inferInstance
  exact isAccessible_sheafification.{u} J

/-! ### Section 6: Finite-Site Specialization (`ℵ₀`-Filtered / Ordinary Filtered Colimits) -/

/-- On a finite site (`[SmallCategory C]` and `[FinCategory C]`), every presheaf colimit of an
ordinary filtered diagram (`[IsFiltered K]`) of `Type w`-valued sheaves is already a `J`-sheaf. -/
theorem isSheaf_of_isColimit_of_finCategory
    {C : Type u} [SmallCategory C] [FinCategory C] {J : GrothendieckTopology C}
    {K : Type z} [Category.{z'} K] [IsFiltered K] [HasColimitsOfShape K (Type w)]
    (F : K ⥤ Sheaf J (Type w)) (E : Cocone (F ⋙ sheafToPresheaf J (Type w)))
    (hE : IsColimit E) :
    Presheaf.IsSheaf J E.pt := by
  let : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hC : HasCardinalLT (Arrow C) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  exact isSheaf_of_isColimit hC F E hE

/-- On a finite site (`[SmallCategory C]` and `[FinCategory C]`), `sheafToPresheaf J (Type w)`
creates colimits of any ordinary filtered shape `K` with `[HasColimitsOfShape K (Type w)]`. -/
@[instance_reducible]
def createsColimitsOfShape_sheafToPresheaf_of_finCategory
    {C : Type u} [SmallCategory C] [FinCategory C] (J : GrothendieckTopology C)
    (K : Type z) [Category.{z'} K] [IsFiltered K] [HasColimitsOfShape K (Type w)] :
    CreatesColimitsOfShape K (sheafToPresheaf J (Type w)) := by
  let : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hC : HasCardinalLT (Arrow C) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  exact createsColimitsOfShape_sheafToPresheaf J hC K

/-- On a finite site (`[SmallCategory C]` and `[FinCategory C]`), `sheafToPresheaf J (Type w)`
preserves colimits of any ordinary filtered shape `K` with `[HasColimitsOfShape K (Type w)]`. -/
theorem preservesColimitsOfShape_sheafToPresheaf_of_finCategory
    {C : Type u} [SmallCategory C] [FinCategory C] (J : GrothendieckTopology C)
    (K : Type z) [Category.{z'} K] [IsFiltered K] [HasColimitsOfShape K (Type w)] :
    PreservesColimitsOfShape K (sheafToPresheaf J (Type w)) := by
  let : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hC : HasCardinalLT (Arrow C) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  exact preservesColimitsOfShape_sheafToPresheaf J hC K

/-- On a finite site (`[SmallCategory C]` and `[FinCategory C]`), `sheafification J (Type w)`
preserves colimits of any ordinary filtered shape `K` with `[HasColimitsOfShape K (Type w)]`
(whenever `[HasWeakSheafify J (Type w)]`, which holds automatically for `w = u` or any `w`). -/
theorem preservesColimitsOfShape_sheafification_of_finCategory
    {C : Type u} [SmallCategory C] [FinCategory C] (J : GrothendieckTopology C)
    [HasWeakSheafify J (Type w)]
    (K : Type z) [Category.{z'} K] [IsFiltered K] [HasColimitsOfShape K (Type w)] :
    PreservesColimitsOfShape K (sheafification J (Type w)) := by
  let : Fact Cardinal.aleph0.{w}.IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsCardinalFiltered K Cardinal.aleph0.{w} := (isCardinalFiltered_aleph0_iff K).2 ‹_›
  have hC : HasCardinalLT (Arrow C) Cardinal.aleph0.{w} :=
    (hasCardinalLT_aleph0_iff (Arrow C)).2 inferInstance
  exact preservesColimitsOfShape_sheafification J hC K

end

end HigherToposTheory.OrdinarySheafCardinalFilteredColimits
