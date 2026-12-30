module

public import HigherToposTheory.Chapter5.AccessibleProducts
public import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
public import HigherToposTheory.Chapter6.LiteralAccessibility

/-!
# Literal `Ind_κ` accessibility for products and accessible subcategories (HTT 5.4.7.2 & 5.4.7.8)

This module promotes [HTT Definition 5.4.7.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469)
(April 9, 2017, printed p. 451) from the compact-generation predicate `IsAccessibleQuasicategory`
(HTT Proposition 5.4.2.2(3)) to the literal `Ind_κ`-presentation definitions of
HTT Definitions 5.4.2.1 (`IsIndKappaAccessible`, `IsIndAccessible`) and 5.4.2.5
(`AccessibleFunctorsDefinition.IsAccessibleFunctor`), and complements
`HigherToposTheory/Chapter5/AccessibleSectionCategories.lean` (`literalAccessibleProductsStatement`,
[HTT Lemma 5.4.7.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=467), April 9, 2017,
printed p. 449) with direct `IsIndAccessible`/`IsIndKappaAccessible` (fixed-`κ` with
`HasCardinalLT`), literal `A : Type u`-indexed, projection-accessibility, and
`AccessibleProductsStatement.{u, u + 1}` forms, using `HigherToposTheory/Chapter6/LiteralAccessibility.lean`.

## Main statements

* **HTT Definition 5.4.2.5 comparison**:
  `AccessibleFunctorsDefinition.isAccessibleFunctor_iff`,
  `AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible`.
* **HTT Lemma 5.4.7.2 (products of accessible ∞-categories & componentwise functor accessibility)**:
  - `isIndKappaAccessible_pi_of_small`, `isIndKappaAccessible_pi`: fixed regular cardinal `κ` with
    `HasCardinalLT` on the index type.
  - `isIndAccessible_pi_of_small`, `isIndAccessible_pi`: a `u`-small product of literally
    accessible ∞-categories in `SSet.{u + 1}` is literally accessible.
  - `isIndAccessibleFunctor_pi_of_small_iff`, `isIndAccessibleFunctor_pi_iff`: for a literally
    accessible domain `D` and a `u`-small family of quasicategories `C`, a functor `F : D ⟶ ∏ᶜ C`
    is accessible (Definition 5.4.2.5) if and only if each composite `F ≫ Pi.π C a` is accessible.
  - `isIndAccessibleFunctor_piProjection_of_small`, `isIndAccessibleFunctor_piProjection`: each
    projection `Pi.π C a` from a `u`-small product of accessible ∞-categories is accessible.
  - `isIndAccessible_pi_and_functor_iff`: combined statement of both clauses of HTT Lemma 5.4.7.2.
  - `accessibleProductsStatement`: discharges `AccessibleProductsStatement.{u, u + 1}` from
    `Chapter5/AccessibleSubcategoryIntersections`.
* **HTT Definition 5.4.7.8 (accessible subcategories)**:
  - `IsIndAccessibleSubcategory`: literal Definition 5.4.7.8 — `fullSubcategory C P` is
    `IsIndAccessible` and its inclusion `(fullSubcategory C P).ι` is an
    `AccessibleFunctorsDefinition.IsAccessibleFunctor`.
  - `isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory`: unconditional equivalence with
    `IsAccessibleFullSubcategory.{u, u + 1}` for quasicategories in `SSet.{u + 1}`.
  - `isIndAccessibleSubcategory_iff_isAccessibleFunctor_inclusion`,
    `IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous`,
    `IsIndAccessibleSubcategory.of_iff`, `IsIndAccessibleSubcategory.top`,
    `IsIndAccessibleSubcategory.bot`, and `IsIndAccessibleSubcategory.iInter` (intersections
    conditional only on `AccessibleJoyalPullbackStatement`, HTT Proposition 5.4.6.6).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Accessible functors comparison (HTT Definition 5.4.2.5) -/

/-- For a quasicategory `C : SSet.{u + 1}`, literal functor accessibility
(`AccessibleFunctorsDefinition.IsAccessibleFunctor`, HTT Definition 5.4.2.5) holds if and only if
`C` is literally accessible (`IsIndAccessible`) and `F` is `κ`-continuous for some `u`-small
regular cardinal `κ` (`HigherToposTheory.IsAccessibleFunctor`). -/
theorem AccessibleFunctorsDefinition.isAccessibleFunctor_iff {C D : SSet.{u + 1}}
    [C.Quasicategory] {F : C ⟶ D} :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      IsIndAccessible.{u} C ∧ HigherToposTheory.IsAccessibleFunctor.{u, u + 1} F :=
  and_congr_left' AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible

/-- When the domain `C : SSet.{u + 1}` is literally accessible (`IsIndAccessible`), literal
functor accessibility (`AccessibleFunctorsDefinition.IsAccessibleFunctor`) agrees with
`HigherToposTheory.IsAccessibleFunctor` (existence of a `u`-small regular `κ` at which `F` is
`IsSmallKappaContinuous`). -/
theorem AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible
    {C D : SSet.{u + 1}} [C.Quasicategory] (hC : IsIndAccessible.{u} C) {F : C ⟶ D} :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      HigherToposTheory.IsAccessibleFunctor.{u, u + 1} F :=
  AccessibleFunctorsDefinition.isAccessibleFunctor_iff.trans (and_iff_right hC)

/-! ### Section 2: Small-indexed products in `SSet.{u + 1}` (HTT Lemma 5.4.7.2) -/

private def piSmallIndexIso {A : Type u} (C : A → SSet.{u + 1}) :
    ∏ᶜ C ≅ ∏ᶜ fun a : ULift.{u + 1} A ↦ C a.down where
  hom := Pi.lift fun a ↦ Pi.π C a.down
  inv := Pi.lift fun a ↦ Pi.π (fun b : ULift.{u + 1} A ↦ C b.down) (ULift.up a)
  hom_inv_id := by
    apply Pi.hom_ext
    intro a
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    rintro ⟨a⟩
    rw [Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, Category.id_comp]

/-- A `u`-small product `∏ᶜ C` of quasicategories in `SSet.{u + 1}` is a quasicategory. -/
theorem quasicategory_pi_of_smallIndex {A : Type u} (C : A → SSet.{u + 1})
    [∀ a, (C a).Quasicategory] : (∏ᶜ C).Quasicategory := by
  let : (∏ᶜ fun a : ULift.{u + 1} A ↦ C a.down).Quasicategory :=
    quasicategory_pi_of_factors fun a ↦ inferInstanceAs (C a.down).Quasicategory
  let e := piSmallIndexIso C
  let : InnerFibration e.hom := (innerFibration_iff _).2 (innerFibrations.of_isIso e.hom)
  exact quasicategory_of_innerFibration e.hom

/-- **HTT Lemma 5.4.7.2 (fixed-`κ` form, `Small.{u}` index).** A `u`-small product of
`κ`-accessible ∞-categories (`IsIndKappaAccessible`) with `HasCardinalLT I κ` is
`κ`-accessible. -/
theorem isIndKappaAccessible_pi_of_small {I : Type (u + 1)} [Small.{u} I]
    {C : I → SSet.{u + 1}} [∀ i, (C i).Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hI : HasCardinalLT I κ)
    (hAcc : ∀ i, IsIndKappaAccessible.{u} (C i) κ) :
    IsIndKappaAccessible.{u} (∏ᶜ C) κ := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors fun i ↦ inferInstance
  exact isIndKappaAccessible_iff.2
    (AccessibleProducts.isKappaAccessibleQuasicategory_pi hκ hI fun i ↦
      isIndKappaAccessible_iff.1 (hAcc i))

/-- **HTT Lemma 5.4.7.2 (fixed-`κ` form, literal small index `A : Type u`).** A `u`-small product
of `κ`-accessible ∞-categories (`IsIndKappaAccessible`) with `HasCardinalLT A κ` is
`κ`-accessible. -/
theorem isIndKappaAccessible_pi {A : Type u} (C : A → SSet.{u + 1})
    [∀ a, (C a).Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hA : HasCardinalLT A κ) (hAcc : ∀ a, IsIndKappaAccessible.{u} (C a) κ) :
    IsIndKappaAccessible.{u} (∏ᶜ C) κ := by
  have hULift : HasCardinalLT (ULift.{u + 1} A) κ :=
    (hasCardinalLT_iff_of_equiv (Equiv.ulift.{u + 1, u} (α := A)) κ).2 hA
  obtain ⟨hκ', C₀, hC₀, e, he⟩ :=
    isIndKappaAccessible_pi_of_small (C := fun a : ULift.{u + 1} A ↦ C a.down) hκ hULift
      fun a ↦ hAcc a.down
  exact ⟨hκ', C₀, hC₀, e ≫ (piSmallIndexIso C).inv,
    SSet.categoricalEquivalences.comp_mem _ _ he (SSet.categoricalEquivalences.of_isIso _)⟩

/-- **HTT Lemma 5.4.7.2 (first clause, `Small.{u}` index).** A `u`-small product of accessible
∞-categories (`IsIndAccessible`, Definition 5.4.2.1) is accessible. -/
theorem isIndAccessible_pi_of_small {I : Type (u + 1)} [Small.{u} I]
    {C : I → SSet.{u + 1}} [∀ i, (C i).Quasicategory]
    (hAcc : ∀ i, IsIndAccessible.{u} (C i)) :
    IsIndAccessible.{u} (∏ᶜ C) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors fun i ↦ inferInstance
  exact isIndAccessible_iff.2
    (AccessibleProducts.isAccessibleQuasicategory_pi fun i ↦ isIndAccessible_iff.1 (hAcc i))

/-- **HTT Lemma 5.4.7.2 (first clause, literal small index `A : Type u`).** A `u`-small product
of accessible ∞-categories (`IsIndAccessible`, Definition 5.4.2.1) is accessible. -/
theorem isIndAccessible_pi {A : Type u} (C : A → SSet.{u + 1})
    [∀ a, (C a).Quasicategory] (hAcc : ∀ a, IsIndAccessible.{u} (C a)) :
    IsIndAccessible.{u} (∏ᶜ C) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_smallIndex C
  exact isIndAccessible_iff.2
    (AccessibleProducts.isAccessibleQuasicategory_pi_of_smallIndex C
      fun a ↦ isIndAccessible_iff.1 (hAcc a))

/-- **HTT Lemma 5.4.7.2 (second clause, `Small.{u}` index).** Let `D` be an accessible
∞-category (`IsIndAccessible`) and `{C i}` a `u`-small family of ∞-categories. A functor
`F : D ⟶ ∏ᶜ C` is accessible (Definition 5.4.2.5) if and only if each projection composite
`F ≫ Pi.π C i` is accessible. -/
theorem isIndAccessibleFunctor_pi_of_small_iff {I : Type (u + 1)} [Small.{u} I]
    {D : SSet.{u + 1}} [D.Quasicategory] {C : I → SSet.{u + 1}} [∀ i, (C i).Quasicategory]
    (hD : IsIndAccessible.{u} D) (F : D ⟶ ∏ᶜ C) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      ∀ i, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (F ≫ Pi.π C i) := by
  simp only [AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible hD]
  exact AccessibleProducts.isAccessibleFunctor_pi_iff (isIndAccessible_iff.1 hD)
    (fun i ↦ inferInstance) F

/-- **HTT Lemma 5.4.7.2 (second clause, literal small index `A : Type u`).** Let `D` be an
accessible ∞-category (`IsIndAccessible`) and `{C a}` a `u`-small family of ∞-categories. A
functor `F : D ⟶ ∏ᶜ C` is accessible (Definition 5.4.2.5) if and only if each projection
composite `F ≫ Pi.π C a` is accessible. -/
theorem isIndAccessibleFunctor_pi_iff {A : Type u} {D : SSet.{u + 1}} [D.Quasicategory]
    (C : A → SSet.{u + 1}) [∀ a, (C a).Quasicategory]
    (hD : IsIndAccessible.{u} D) (F : D ⟶ ∏ᶜ C) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
      ∀ a, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (F ≫ Pi.π C a) := by
  simp only [AccessibleFunctorsDefinition.isAccessibleFunctor_iff_of_isIndAccessible hD]
  exact AccessibleProducts.isAccessibleFunctor_pi_of_smallIndex_iff C
    (isIndAccessible_iff.1 hD) (fun a ↦ inferInstance) F

/-- Each projection `Pi.π C i : ∏ᶜ C ⟶ C i` from a `u`-small product of accessible ∞-categories
is an accessible functor (Definition 5.4.2.5). -/
theorem isIndAccessibleFunctor_piProjection_of_small {I : Type (u + 1)} [Small.{u} I]
    {C : I → SSet.{u + 1}} [∀ i, (C i).Quasicategory]
    (hAcc : ∀ i, IsIndAccessible.{u} (C i)) (i : I) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (Pi.π C i) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_factors fun j ↦ inferInstance
  have hProd : IsIndAccessible.{u} (∏ᶜ C) := isIndAccessible_pi_of_small hAcc
  have hId : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (𝟙 (∏ᶜ C)) :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.id
      (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hProd)
  have hAll := (isIndAccessibleFunctor_pi_of_small_iff hProd (𝟙 (∏ᶜ C))).1 hId i
  simpa only [Category.id_comp] using hAll

/-- Each projection `Pi.π C a : ∏ᶜ C ⟶ C a` from a `u`-small product of accessible ∞-categories
(indexed by `A : Type u`) is an accessible functor (Definition 5.4.2.5). -/
theorem isIndAccessibleFunctor_piProjection {A : Type u} (C : A → SSet.{u + 1})
    [∀ a, (C a).Quasicategory] (hAcc : ∀ a, IsIndAccessible.{u} (C a)) (a : A) :
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (Pi.π C a) := by
  let : (∏ᶜ C).Quasicategory := quasicategory_pi_of_smallIndex C
  have hProd : IsIndAccessible.{u} (∏ᶜ C) := isIndAccessible_pi C hAcc
  have hId : AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (𝟙 (∏ᶜ C)) :=
    AccessibleFunctorsDefinition.IsAccessibleFunctor.id
      (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hProd)
  have hAll := (isIndAccessibleFunctor_pi_iff C hProd (𝟙 (∏ᶜ C))).1 hId a
  simpa only [Category.id_comp] using hAll

/-- **HTT Lemma 5.4.7.2 (combined literal statement).** Let `{C a}_{a ∈ A}` be a `u`-small family
of accessible ∞-categories (`IsIndAccessible`, Definition 5.4.2.1). Then `∏ᶜ C` is accessible,
and for every accessible ∞-category `D`, a functor `F : D ⟶ ∏ᶜ C` is accessible
(Definition 5.4.2.5) if and only if each composite `F ≫ Pi.π C a` is accessible. -/
theorem isIndAccessible_pi_and_functor_iff {A : Type u} (C : A → SSet.{u + 1})
    [∀ a, (C a).Quasicategory] (hAcc : ∀ a, IsIndAccessible.{u} (C a)) :
    IsIndAccessible.{u} (∏ᶜ C) ∧
      ∀ {D : SSet.{u + 1}} [D.Quasicategory], IsIndAccessible.{u} D →
        ∀ F : D ⟶ ∏ᶜ C,
          AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} F ↔
            ∀ a, AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (F ≫ Pi.π C a) :=
  ⟨isIndAccessible_pi C hAcc, fun hD F ↦ isIndAccessibleFunctor_pi_iff C hD F⟩

/-- Discharges `AccessibleProductsStatement.{u, u + 1}` from
`Chapter5/AccessibleSubcategoryIntersections`. -/
theorem accessibleProductsStatement : AccessibleProductsStatement.{u, u + 1} := by
  intro A X hX
  refine ⟨AccessibleProducts.isAccessibleQuasicategory_pi_of_smallIndex X hX, fun D hD F ↦ ?_⟩
  exact AccessibleProducts.isAccessibleFunctor_pi_of_smallIndex_iff X hD
    (fun a ↦ (hX a).2.choose_spec.1.quasicategory) F

/-! ### Section 3: Literal accessible subcategories (HTT Definition 5.4.7.8) -/

/-- **HTT Definition 5.4.7.8** (April 9, 2017, printed p. 451, PDF p. 469), under literal
`Ind_κ` accessibility (Definitions 5.4.2.1 and 5.4.2.5): for an ∞-category `C : SSet.{u + 1}`,
the full subcategory `fullSubcategory C P` spanned by `P : ObjectProperty C.HomotopyCategory`
is an accessible subcategory of `C` if `fullSubcategory C P` is accessible (`IsIndAccessible`)
and its inclusion `(fullSubcategory C P).ι` into `C` is an accessible functor
(`AccessibleFunctorsDefinition.IsAccessibleFunctor`). -/
@[expose] def IsIndAccessibleSubcategory (C : SSet.{u + 1})
    (P : ObjectProperty C.HomotopyCategory) : Prop :=
  IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) ∧
    AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory C P).ι

/-- For a quasicategory `C : SSet.{u + 1}`, the literal Definition 5.4.7.8 predicate
`IsIndAccessibleSubcategory` is unconditionally equivalent to `IsAccessibleFullSubcategory`
(from `Chapter5/AccessibleSubcategoryIntersections`). -/
theorem isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory
    {C : SSet.{u + 1}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory} :
    IsIndAccessibleSubcategory.{u} C P ↔ IsAccessibleFullSubcategory.{u, u + 1} C P := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  constructor
  · rintro ⟨hInd, hFun⟩
    exact ⟨isIndAccessible_iff.1 hInd, hFun.2⟩
  · rintro ⟨hAcc, hFun⟩
    have hInd : IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1}) :=
      isIndAccessible_iff.2 hAcc
    exact ⟨hInd, AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hInd, hFun⟩

/-- Because `AccessibleFunctorsDefinition.IsAccessibleFunctor` already asserts literal
accessibility of its domain, a full subcategory of a quasicategory `C : SSet.{u + 1}` is an
accessible subcategory if and only if its inclusion `(fullSubcategory C P).ι` is an accessible
functor. -/
theorem isIndAccessibleSubcategory_iff_isAccessibleFunctor_inclusion
    {C : SSet.{u + 1}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory} :
    IsIndAccessibleSubcategory.{u} C P ↔
      AccessibleFunctorsDefinition.IsAccessibleFunctor.{u} (fullSubcategory C P).ι := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  constructor
  · exact And.right
  · intro hFun
    exact ⟨AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.1 hFun.1, hFun⟩

/-- Constructor for `IsIndAccessibleSubcategory` from literal accessibility of `fullSubcategory C P`
and `κ`-continuity of its inclusion at a `u`-small regular cardinal `κ`. -/
theorem IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous
    {C : SSet.{u + 1}} [C.Quasicategory] {P : ObjectProperty C.HomotopyCategory}
    (hD : IsIndAccessible.{u} (fullSubcategory C P : SSet.{u + 1})) {κ : Cardinal.{u}}
    (hι : IsSmallKappaContinuous.{u + 1, u, u} (fullSubcategory C P).ι κ) :
    IsIndAccessibleSubcategory.{u} C P := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  exact ⟨hD, AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hD, κ, hι⟩

/-- Pointwise-equivalent object predicates define the same accessible subcategories. -/
theorem IsIndAccessibleSubcategory.of_iff {C : SSet.{u + 1}}
    {P Q : ObjectProperty C.HomotopyCategory} (hPQ : ∀ x, P x ↔ Q x) :
    IsIndAccessibleSubcategory.{u} C P ↔ IsIndAccessibleSubcategory.{u} C Q := by
  have hEq : P = Q := by
    ext x
    exact hPQ x
  subst hEq
  rfl

/-- Every accessible ∞-category `C` is an accessible subcategory of itself (`P = ⊤`). -/
theorem IsIndAccessibleSubcategory.top {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsIndAccessible.{u} C) :
    IsIndAccessibleSubcategory.{u} C ⊤ := by
  let : (fullSubcategory C ⊤ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory ⊤
  have hTop : fullSubcategory C ⊤ = ⊤ := by
    ext d x
    simp [mem_fullSubcategory_obj]
  have hIso : IsIso (fullSubcategory C ⊤).ι := by
    rw [hTop]
    exact inferInstanceAs (IsIso (⊤ : C.Subcomplex).ι)
  have hEquiv : SSet.categoricalEquivalences (fullSubcategory C ⊤).ι :=
    SSet.categoricalEquivalences.of_isIso _
  have hInd : IsIndAccessible.{u} (fullSubcategory C ⊤ : SSet.{u + 1}) :=
    isIndAccessible_iff.2 ((isIndAccessible_iff.1 hC).of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (inv (fullSubcategory C ⊤).ι)))
  exact ⟨hInd, AccessibleFunctorsDefinition.IsAccessibleFunctor.of_categoricalEquivalences hEquiv
    (AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible.2 hInd)⟩

private theorem isEmpty_fullSubcategory_bot {C : SSet.{u + 1}} (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((fullSubcategory C ⊥ : SSet.{u + 1}).obj d) :=
  ⟨fun x ↦ x.property (SimplexCategory.const ⦋0⦌ d.unop 0)⟩

private def fullSubcategoryBotIsoEmptyCoprod (C : SSet.{u + 1}) :
    (fullSubcategory C ⊥ : SSet.{u + 1}) ≅
      ∐ (fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u + 1})) where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦ (isEmpty_fullSubcategory_bot d).elim x
      naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        (isEmpty_fullSubcategory_bot _).elim x }
  inv := Sigma.desc fun a ↦ PEmpty.elim a
  hom_inv_id := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    exact (isEmpty_fullSubcategory_bot d).elim x
  inv_hom_id := by
    apply Limits.Sigma.hom_ext
    intro a
    exact PEmpty.elim a

/-- The empty full subcategory (`P = ⊥`) of any quasicategory `C : SSet.{u + 1}` is an accessible
subcategory of `C`. -/
theorem IsIndAccessibleSubcategory.bot {C : SSet.{u + 1}} [C.Quasicategory] :
    IsIndAccessibleSubcategory.{u} C ⊥ := by
  let : (fullSubcategory C ⊥ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory ⊥
  let e := fullSubcategoryBotIsoEmptyCoprod C
  have hEmptyAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u}
      (∐ (fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u + 1}))) Cardinal.aleph0.{u} :=
    isKappaAccessibleQuasicategory_empty.{u, u + 1}
      (fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u + 1})) Cardinal.isRegular_aleph0
  let : (∐ (fun _ : PEmpty.{u + 1} ↦ (Δ[0] : SSet.{u + 1}))).Quasicategory := hEmptyAcc.1.quasicategory
  have hBotAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u}
      (fullSubcategory C ⊥ : SSet.{u + 1}) Cardinal.aleph0.{u} :=
    isKappaAccessibleQuasicategory_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) hEmptyAcc
  have hInd : IsIndAccessible.{u} (fullSubcategory C ⊥ : SSet.{u + 1}) :=
    ⟨Cardinal.aleph0.{u}, isIndKappaAccessible_iff.2 hBotAcc⟩
  refine IsIndAccessibleSubcategory.of_isAccessible_and_isSmallKappaContinuous hInd
    (κ := Cardinal.aleph0.{u}) ⟨hBotAcc.1, inferInstance, fun {K} _ _ c _ ↦ ?_⟩
  exact (isEmpty_fullSubcategory_bot (op ⦋0⦌)).elim (c.app (op ⦋0⦌) (simplicialRightConeVertex K))

/-- **Toward HTT Proposition 5.4.7.10** under literal `Ind_κ` accessibility (discharging
`AccessibleProductsStatement` via `accessibleProductsStatement`, conditional only on
`AccessibleJoyalPullbackStatement`, i.e., HTT Proposition 5.4.6.6). -/
theorem IsIndAccessibleSubcategory.iInter
    (hPull : AccessibleJoyalPullbackStatement.{u, u + 1})
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsIndAccessible.{u} C)
    {A : Type u} (P : A → ObjectProperty C.HomotopyCategory)
    [∀ a, (P a).IsClosedUnderIsomorphisms]
    (hP : ∀ a, IsIndAccessibleSubcategory.{u} C (P a)) :
    IsIndAccessibleSubcategory.{u} C (fun x ↦ ∀ a, P a x) :=
  isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.2
    (IsAccessibleFullSubcategory.iInter accessibleProductsStatement hPull
      (isIndAccessible_iff.1 hC) P
      fun a ↦ isIndAccessibleSubcategory_iff_isAccessibleFullSubcategory.1 (hP a))

end

end HigherToposTheory
