module

import HigherToposTheory.Chapter1.ReedyCoendQuillenBifunctor
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Logic.Function.Iterate

/-!
# Positive witness and counterexample for HTT Proposition A.2.9.26

1. **Positive witness (corrected HTT Proposition A.2.9.26):**
   With `Type` endowed with the `(mono, epi, ⊤)` model structure and Cartesian product
   `prodBifunctor : Type ⥤ Type ⥤ Type`, we prove `prodBifunctor` is a left Quillen
   bifunctor and instantiate `isLeftQuillenBifunctor_coendBifunctor` on `SimplexCategory`
   (`simplexReedyCategory`). We then apply its pushout-product axiom to the genuinely moving
   (nonconstant) Reedy cofibration `∅ ⟶ Δ[1]` in `SimplexCategoryᵒᵖ ⥤ Type`: its coend
   pushout-product with any Reedy cofibration in `SimplexCategory ⥤ Type` is injective.

2. **Counterexample to the uncorrected printed statement (Hub #2852):**
   On the one-object printed Reedy category `SingleObj (Multiplicative ℕ)` (`left = ⊤`,
   `right = isomorphisms`, violating `HasTrivialEndomorphisms`), we exhibit two explicit
   3-element moving `ℕ`-set inclusions `f : F ⟶ F'` and `g : G ⟶ G'` satisfying the printed
   Reedy cofibration condition `(C)` on `J` and `Jᵒᵖ`, whose coend pushout-product
   `∫(F', G) ⊔_{∫(F, G)} ∫(F, G') ⟶ ∫(F', G')` fails to be injective (hence is not a
   cofibration in `Type`).
-/

namespace HigherToposTheory.Examples.ReedyCoendQuillenBifunctor

open CategoryTheory Limits Opposite HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.ReedyCategory

section SetModelAndProd

local instance setCofibrations : CategoryWithCofibrations Type :=
  ⟨MorphismProperty.monomorphisms Type⟩
local instance setFibrations : CategoryWithFibrations Type :=
  ⟨MorphismProperty.epimorphisms Type⟩
local instance setWeakEquivalences : CategoryWithWeakEquivalences Type :=
  ⟨⊤⟩

private theorem liftInjectionSurjection {A B X Y : Type} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Function.Injective i) (hp : Function.Surjective p) : HasLiftingProperty i p := by
  classical
  refine ⟨fun {f g} sq ↦ ?_⟩
  let d (b : B) : X :=
    if h : ∃ a, i a = b then f h.choose else (hp (g b)).choose
  refine CommSq.HasLift.mk' ⟨TypeCat.ofHom d, ?_, ?_⟩
  · ext a
    change d (i a) = f a
    have h : ∃ a', i a' = i a := ⟨a, rfl⟩
    rw [show d (i a) = f h.choose from dite_eq_left h, hi h.choose_spec]
  · ext b
    change p (d b) = g b
    by_cases h : ∃ a, i a = b
    · rw [show d b = f h.choose from dite_eq_left h]
      exact (types_congr_hom sq.w h.choose).trans (congrArg g h.choose_spec)
    · rw [show d b = (hp (g b)).choose from dite_eq_right h]
      exact (hp (g b)).choose_spec

private theorem setFactorization :
    (cofibrations Type).HasFactorization (fibrations Type) := by
  refine ⟨fun {A B} f ↦ ⟨⟨A ⊕ B, TypeCat.ofHom Sum.inl, TypeCat.ofHom (Sum.elim f id), rfl, ?_, ?_⟩⟩⟩
  · exact (mono_iff_injective _).2 Sum.inl_injective
  · exact (epi_iff_surjective _).2 (fun b ↦ ⟨Sum.inr b, rfl⟩)

private theorem setModelAxioms : ModelCategoryAxioms.{0, 1, 0, 0} Type where
  hasLimits := inferInstance
  hasColimits := inferInstance
  twoOutOfThree := inferInstanceAs (⊤ : MorphismProperty Type).HasTwoOutOfThreeProperty
  cofibrationsRetracts :=
    inferInstanceAs (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  fibrationsRetracts :=
    inferInstanceAs (MorphismProperty.epimorphisms Type).IsStableUnderRetracts
  weakEquivalencesRetracts := ⟨by intros; trivial⟩
  liftCofibration i p hi hp :=
    liftInjectionSurjection i p ((mono_iff_injective _).1 hi) ((epi_iff_surjective _).1 hp.1)
  liftTrivialCofibration i p hi hp :=
    liftInjectionSurjection i p ((mono_iff_injective _).1 hi.1) ((epi_iff_surjective _).1 hp)
  factorCofibration := by
    change (cofibrations Type).HasFactorization (fibrations Type ⊓ ⊤)
    simpa only [inf_top_eq] using setFactorization
  factorTrivialCofibration := by
    change (cofibrations Type ⊓ ⊤).HasFactorization (fibrations Type)
    simpa only [inf_top_eq] using setFactorization

@[instance_reducible]
private def setModel : ModelCategory Type := setModelAxioms.toModelCategory

local instance : ModelCategory Type := setModel

/-- The Cartesian product bifunctor `Type ⥤ Type ⥤ Type`. -/
def prodBifunctor : Type ⥤ Type ⥤ Type where
  obj X :=
    { obj := fun Y ↦ X × Y
      map := fun g ↦ TypeCat.ofHom (fun p ↦ (p.1, g p.2))
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  map f :=
    { app := fun _ ↦ TypeCat.ofHom (fun p ↦ (f p.1, p.2))
      naturality := fun _ _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Right adjoint to `prodBifunctor.obj X` (`Y ↦ (X → Y)`). -/
private def homRightFunctor (X : Type) : Type ⥤ Type where
  obj Z := X → Z
  map h := TypeCat.ofHom (fun k x ↦ h (k x))
  map_id _ := rfl
  map_comp _ _ := rfl

private def prodAdjRight (X : Type) : prodBifunctor.obj X ⊣ homRightFunctor X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ TypeCat.ofHom (fun y x ↦ f (x, y))
          invFun := fun g ↦ TypeCat.ofHom (fun p ↦ g p.2 p.1)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

private def prodAdjLeft (Y : Type) : prodBifunctor.flip.obj Y ⊣ homRightFunctor Y :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ ↦
        { toFun := fun f ↦ TypeCat.ofHom (fun x y ↦ f (x, y))
          invFun := fun g ↦ TypeCat.ofHom (fun p ↦ g p.1 p.2)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The Cartesian product on `Type` is a left Quillen bifunctor for the `(mono, epi, ⊤)`
model structure. -/
theorem isLeftQuillenBifunctor_prod : IsLeftQuillenBifunctor prodBifunctor := by
  refine ⟨fun X ↦ (prodAdjRight X).leftAdjoint_preservesColimits,
    fun Y ↦ (prodAdjLeft Y).leftAdjoint_preservesColimits, ?_⟩
  intro X Y K L i j P hi hj
  have hi_inj : Function.Injective i := (mono_iff_injective i).1 ((cofibration_iff i).1 hi)
  have hj_inj : Function.Injective j := (mono_iff_injective j).1 ((cofibration_iff j).1 hj)
  have hP_inj : Function.Injective P.ι := by
    have hsurj : ∀ z : P.pt, (∃ p : Y × K, P.inl p = z) ∨ (∃ q : X × L, P.inr q = z) := by
      intro z
      obtain ⟨s, u, rfl⟩ := Types.jointly_surjective_of_isColimit P.isPushout.isColimit z
      cases s with
      | none =>
        refine Or.inl ⟨(i u.1, u.2), ?_⟩
        exact types_congr_hom (P.isPushout.cocone.w WalkingSpan.Hom.fst) u
      | some b =>
        cases b with
        | left => exact Or.inl ⟨u, rfl⟩
        | right => exact Or.inr ⟨u, rfl⟩
    intro z₁ z₂ hEq
    rcases hsurj z₁ with ⟨⟨y₁, k₁⟩, rfl⟩ | ⟨⟨x₁, l₁⟩, rfl⟩ <;>
      rcases hsurj z₂ with ⟨⟨y₂, k₂⟩, rfl⟩ | ⟨⟨x₂, l₂⟩, rfl⟩
    · have h1 := types_congr_hom P.inl_ι (y₁, k₁)
      have h2 := types_congr_hom P.inl_ι (y₂, k₂)
      have hpair : (y₁, j k₁) = (y₂, j k₂) := h1.symm.trans (hEq.trans h2)
      have hy : y₁ = y₂ := congrArg Prod.fst hpair
      have hk : k₁ = k₂ := hj_inj (congrArg Prod.snd hpair)
      subst hy; subst hk; rfl
    · have h1 := types_congr_hom P.inl_ι (y₁, k₁)
      have h2 := types_congr_hom P.inr_ι (x₂, l₂)
      have hpair : (y₁, j k₁) = (i x₂, l₂) := h1.symm.trans (hEq.trans h2)
      have hy : y₁ = i x₂ := congrArg Prod.fst hpair
      have hl : l₂ = j k₁ := (congrArg Prod.snd hpair).symm
      subst hy; subst hl
      exact types_congr_hom P.isPushout.w (x₂, k₁)
    · have h1 := types_congr_hom P.inr_ι (x₁, l₁)
      have h2 := types_congr_hom P.inl_ι (y₂, k₂)
      have hpair : (i x₁, l₁) = (y₂, j k₂) := h1.symm.trans (hEq.trans h2)
      have hy : y₂ = i x₁ := (congrArg Prod.fst hpair).symm
      have hl : l₁ = j k₂ := congrArg Prod.snd hpair
      subst hy; subst hl
      exact (types_congr_hom P.isPushout.w (x₁, k₂)).symm
    · have h1 := types_congr_hom P.inr_ι (x₁, l₁)
      have h2 := types_congr_hom P.inr_ι (x₂, l₂)
      have hpair : (i x₁, l₁) = (i x₂, l₂) := h1.symm.trans (hEq.trans h2)
      have hx : x₁ = x₂ := hi_inj (congrArg Prod.fst hpair)
      have hl : l₁ = l₂ := congrArg Prod.snd hpair
      subst hx; subst hl; rfl
  have hcof : Cofibration P.ι := (cofibration_iff _).2 ((mono_iff_injective _).2 hP_inj)
  exact ⟨hcof, fun _ ↦ (mem_trivialCofibrations_iff _).2 ⟨hcof, (weakEquivalence_iff _).2 trivial⟩⟩

/-! ### Part 1: Genuinely moving positive witness of corrected HTT Proposition A.2.9.26 -/

private theorem simplexEndo : simplexReedyCategory.HasTrivialEndomorphisms :=
  simplexReedyCategory_hasTrivialEndomorphisms

/-- Concrete instantiation of corrected HTT Proposition A.2.9.26 on `SimplexCategory`:
the coend bifunctor `(SimplexCategory ⥤ Type) ⥤ (SimplexCategoryᵒᵖ ⥤ Type) ⥤ Type`
is a left Quillen bifunctor for the Reedy model structures. -/
theorem isLeftQuillenBifunctor_simplexCoend :
    letI := reedyCategoryWithCofibrations simplexReedyCategory Type
    letI := reedyCategoryWithFibrations simplexReedyCategory Type
    letI := reedyCategoryWithWeakEquivalences SimplexCategory Type
    letI := reedyModelCategory simplexReedyCategory Type simplexEndo
    letI := reedyCategoryWithCofibrations simplexReedyCategory.op Type
    letI := reedyCategoryWithFibrations simplexReedyCategory.op Type
    letI := reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ Type
    letI := reedyModelCategory simplexReedyCategory.op Type simplexEndo.op
    IsLeftQuillenBifunctor (coendBifunctor (J := SimplexCategory) prodBifunctor) :=
  isLeftQuillenBifunctor_coendBifunctor simplexReedyCategory simplexEndo
    prodBifunctor isLeftQuillenBifunctor_prod

/-- A genuinely moving (nonconstant) simplicial set: `Δ[1] = yoneda.obj [1]`. -/
def movingSimplicial : SimplexCategoryᵒᵖ ⥤ Type :=
  yoneda.obj (SimplexCategory.mk 1)

/-- `movingSimplicial` is genuinely moving (nonconstant): the two face maps
`δ 0, δ 1 : [0] ⟶ [1]` send `𝟙 [1]` to distinct 0-simplices. -/
theorem movingSimplicial_nonconstant :
    movingSimplicial.map (SimplexCategory.δ (0 : Fin 2)).op (𝟙 (SimplexCategory.mk 1)) ≠
      movingSimplicial.map (SimplexCategory.δ (1 : Fin 2)).op (𝟙 (SimplexCategory.mk 1)) := by
  intro h
  have h0 := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 ↦ f.toOrderHom 0) h
  change (1 : Fin 2) = (0 : Fin 2) at h0
  exact absurd h0 (by decide)

set_option backward.isDefEq.respectTransparency false in
/-- Every representable simplicial set `yoneda.obj k` has injective latching maps in
`SimplexCategoryᵒᵖ ⥤ Type`. -/
private theorem latchingMap_yoneda_injective (k n : SimplexCategory) :
    Function.Injective (latchingMap (yoneda.obj k) simplexReedyCategory.op (op n)) := by
  let D := rightSieveDiagram (yoneda.obj k) (simplexReedyCategory.op.latchingObjects (op n))
  intro x₁ x₂ hEq
  obtain ⟨a₁, u₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x₁
  obtain ⟨a₂, u₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x₂
  have hu : a₁.obj.hom.hom.unop ≫ u₁ = a₂.obj.hom.hom.unop ≫ u₂ := by
    have h1 := types_congr_hom
      (latchingMap_ι (yoneda.obj k) simplexReedyCategory.op (op n) a₁) u₁
    have h2 := types_congr_hom
      (latchingMap_ι (yoneda.obj k) simplexReedyCategory.op (op n) a₂) u₂
    exact h1.symm.trans (hEq.trans h2)
  obtain ⟨d⟩ := simplexReedyCategory.factorizationSystem.hasFactorization.nonempty_mapFactorizationData
    (a₁.obj.hom.hom.unop ≫ u₁)
  have liftTo : ∀ (a : (simplexReedyCategory.op.latchingObjects (op n)).FullSubcategory)
      (u : a.obj.left.obj.unop ⟶ k) (hfac : a.obj.hom.hom.unop ≫ u = a₁.obj.hom.hom.unop ≫ u₁),
      ∃ j : a.obj.left.obj.unop ⟶ d.Z,
        simplexReedyCategory.left j ∧ a.obj.hom.hom.unop ≫ j = d.i ∧ j ≫ d.p = u := by
    intro a u hfac
    have hsq : CommSq d.i a.obj.hom.hom.unop d.p u := ⟨by rw [hfac, d.fac]⟩
    have hL : HasUniqueLiftingProperty a.obj.hom.hom.unop d.p :=
      (simplexReedyCategory.factorizationSystem.left_iff _).1 a.obj.hom.property d.p d.hp
    obtain ⟨l, ⟨hl1, hl2⟩, _⟩ := hasUniqueLiftingProperty_iff.1 hL hsq
    have hleft : simplexReedyCategory.left l := by
      rw [simplexReedyCategory_left_iff]
      intro y
      obtain ⟨x, hx⟩ := (simplexReedyCategory_left_iff d.i).1 d.hi y
      exact ⟨a.obj.hom.hom.unop.toOrderHom x, by
        simpa only [← hl1, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply] using hx⟩
    exact ⟨l, hleft, hl1, hl2⟩
  obtain ⟨j₁, hj₁l, hj₁i, hj₁u⟩ := liftTo a₁ u₁ rfl
  obtain ⟨j₂, hj₂l, hj₂i, hj₂u⟩ := liftTo a₂ u₂ hu.symm
  have hd_ne : op d.Z ≠ op n := by
    intro hEqn
    have hEq' : d.Z = n := (op_inj_iff _ _).1 hEqn
    have hne : a₁.obj.left.obj.unop ≠ n := fun e ↦ a₁.property (congrArg op e)
    have hlt := SimplexCategory.reedyStructure.deg_lt_of_reedyStep
      (reedyStep_iff.2 ⟨hne, Or.inr ⟨a₁.obj.hom.hom.unop, a₁.obj.hom.property⟩⟩)
    have hle := SimplexCategory.reedyStructure.le₁ j₁ hj₁l
    rw [hEq'] at hle
    exact not_lt_of_ge hle hlt
  let a₀ : (simplexReedyCategory.op.latchingObjects (op n)).FullSubcategory :=
    ⟨Over.mk (⟨d.i.op, d.hi⟩ :
      (⟨op d.Z⟩ : WideSubcategory simplexReedyCategory.op.right) ⟶ ⟨op n⟩), hd_ne⟩
  let m₁ : a₀ ⟶ a₁ := ObjectProperty.homMk
    (Over.homMk ⟨j₁.op, hj₁l⟩ (by
      show (⟨j₁.op ≫ a₁.obj.hom.hom, _⟩ :
          (⟨op d.Z⟩ : WideSubcategory simplexReedyCategory.op.right) ⟶ ⟨op n⟩) = ⟨d.i.op, d.hi⟩
      have h : j₁.op ≫ a₁.obj.hom.hom = d.i.op := by
        simpa only [op_comp, Quiver.Hom.op_unop] using congrArg Quiver.Hom.op hj₁i
      simp only [h]))
  let m₂ : a₀ ⟶ a₂ := ObjectProperty.homMk
    (Over.homMk ⟨j₂.op, hj₂l⟩ (by
      show (⟨j₂.op ≫ a₂.obj.hom.hom, _⟩ :
          (⟨op d.Z⟩ : WideSubcategory simplexReedyCategory.op.right) ⟶ ⟨op n⟩) = ⟨d.i.op, d.hi⟩
      have h : j₂.op ≫ a₂.obj.hom.hom = d.i.op := by
        simpa only [op_comp, Quiver.Hom.op_unop] using congrArg Quiver.Hom.op hj₂i
      simp only [h]))
  have hι₁ := types_congr_hom (colimit.w D m₁) d.p
  have hι₂ := types_congr_hom (colimit.w D m₂) d.p
  change colimit.ι D a₁ (j₁ ≫ d.p) = colimit.ι D a₀ d.p at hι₁
  change colimit.ι D a₂ (j₂ ≫ d.p) = colimit.ι D a₀ d.p at hι₂
  rw [hj₁u] at hι₁
  rw [hj₂u] at hι₂
  exact hι₁.trans hι₂.symm

/-- Genuinely moving Reedy cofibration in `SimplexCategoryᵒᵖ ⥤ Type`: `∅ ⟶ Δ[1]`. -/
def movingSimplicialInclusion :
    (Functor.const SimplexCategoryᵒᵖ).obj PEmpty ⟶ movingSimplicial where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact x.elim

theorem movingSimplicialInclusion_isReedyCofibration :
    letI := reedyCategoryWithCofibrations simplexReedyCategory.op Type
    Cofibration movingSimplicialInclusion := by
  let : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ Type) :=
    reedyCategoryWithCofibrations simplexReedyCategory.op Type
  rw [cofibration_iff]
  intro n
  rw [show cofibrations Type = MorphismProperty.monomorphisms Type from rfl]
  rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
  let l0 := latchingMap ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty) simplexReedyCategory.op n
  let i0 := rightSieveColimitMap movingSimplicialInclusion
    (simplexReedyCategory.op.latchingObjects n)
  let D0 := rightSieveDiagram ((Functor.const SimplexCategoryᵒᵖ).obj PEmpty)
    (simplexReedyCategory.op.latchingObjects n)
  have hEmpty : IsEmpty (colimit D0) := ⟨fun x ↦ by
    obtain ⟨_, e, _⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D0) x
    exact e.elim⟩
  have hInrSurj : Function.Surjective (pushout.inr l0 i0) := by
    intro z
    obtain ⟨s, u, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (span l0 i0)) z
    cases s with
    | none => exact (hEmpty.false u).elim
    | some b =>
      cases b with
      | left => exact u.elim
      | right => exact ⟨u, rfl⟩
  intro z₁ z₂ hEq
  obtain ⟨y₁, rfl⟩ := hInrSurj z₁
  obtain ⟨y₂, rfl⟩ := hInrSurj z₂
  have hL : latchingMap movingSimplicial simplexReedyCategory.op n y₁ =
      latchingMap movingSimplicial simplexReedyCategory.op n y₂ := by
    have h1 := types_congr_hom
      (pushout.inr_desc (movingSimplicialInclusion.app n)
        (latchingMap movingSimplicial simplexReedyCategory.op n)
        (latchingSquare movingSimplicialInclusion simplexReedyCategory.op n)) y₁
    have h2 := types_congr_hom
      (pushout.inr_desc (movingSimplicialInclusion.app n)
        (latchingMap movingSimplicial simplexReedyCategory.op n)
        (latchingSquare movingSimplicialInclusion simplexReedyCategory.op n)) y₂
    exact h1.symm.trans (hEq.trans h2)
  exact congrArg (pushout.inr l0 i0) (latchingMap_yoneda_injective (SimplexCategory.mk 1) n.unop hL)

/-- Applying corrected HTT Proposition A.2.9.26 (`isLeftQuillenBifunctor_simplexCoend`) to the
moving Reedy cofibration `movingSimplicialInclusion : ∅ ⟶ Δ[1]`: for every Reedy cofibration
`i` of cosimplicial sets and every chosen pushout, the coend pushout-product map is a
cofibration of `Type`, that is, a monomorphism. -/
theorem mono_coendPushoutProduct_movingSimplicialInclusion
    {X Y : SimplexCategory ⥤ Type} (i : X ⟶ Y)
    (hi : letI := reedyCategoryWithCofibrations simplexReedyCategory Type
      Cofibration i)
    (P : (coendBifunctor (J := SimplexCategory) prodBifunctor).PushoutObjObj i
      movingSimplicialInclusion) :
    Mono P.ι := by
  have h := (isLeftQuillenBifunctor_simplexCoend.2.2 i movingSimplicialInclusion P hi
    movingSimplicialInclusion_isReedyCofibration).1
  exact (MorphismProperty.monomorphisms.iff _).1 ((cofibration_iff _).1 h)

/-! ### Part 2: Counterexample to uncorrected printed HTT Proposition A.2.9.26 (Hub #2852) -/

private abbrev J := SingleObj (Multiplicative ℕ)
private abbrev star : J := SingleObj.star _
private abbrev gen : star ⟶ star := Multiplicative.ofAdd 1

private theorem eqToHom_toAdd {a b : J} (h : a = b) :
    Multiplicative.toAdd (eqToHom h : a ⟶ b) = 0 := by
  cases h; rfl

/-- The printed Reedy category on `SingleObj (Multiplicative ℕ)` (`left = ⊤`,
`right = isomorphisms`), which satisfies HTT Definition A.2.9.1 without
`HasTrivialEndomorphisms`. -/
def printedMonoidReedy : ReedyCategory J where
  left := ⊤
  right := MorphismProperty.isomorphisms J
  factorizationSystem := IsOrthogonalFactorizationSystem.top_isomorphisms
  iso_eqToHom {a b} f h := by
    have eq := IsIso.hom_inv_id f
    change Multiplicative.toAdd (inv f : Multiplicative ℕ) + Multiplicative.toAdd f = 0 at eq
    let hEq : a = b := Subsingleton.elim _ _
    exact ⟨hEq, (Nat.add_eq_zero_iff.mp eq).2.trans (eqToHom_toAdd hEq).symm⟩
  wellFounded_step := ⟨fun a ↦ ⟨a, fun b h ↦ ((reedyStep_iff.mp h).1 (Subsingleton.elim b a)).elim⟩⟩

private def stepSub : Bool → Bool := fun _ ↦ true

private def stepSup : Option Bool → Option Bool
  | none => some false
  | some _ => some true

private theorem stepSup_some (b : Bool) : stepSup (some b) = some (stepSub b) := rfl

private theorem stepSup_iterate_some (n : ℕ) (b : Bool) :
    stepSup^[n] (some b) = some (stepSub^[n] b) := by
  induction n generalizing b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, stepSup_some]
    exact ih (stepSub b)

private theorem stepSup_iterate_pos_ne_none (n : ℕ) (hn : 0 < n) (x : Option Bool) :
    stepSup^[n] x ≠ none := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    rw [Function.iterate_succ_apply']
    cases stepSup^[k] x <;> simp [stepSup]

private theorem stepSub_iterate_pos (n : ℕ) (hn : 0 < n) (b : Bool) :
    stepSub^[n] b = true := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    rw [Function.iterate_succ_apply']
    rfl

/-- Two-element moving `ℕ`-set `F` (`false ↦ true`, `true ↦ true`). -/
private def diagF : J ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (stepSub^[Multiplicative.toAdd f])
  map_id _ := rfl
  map_comp f g := by
    ext b
    exact Function.iterate_add_apply stepSub (Multiplicative.toAdd g) (Multiplicative.toAdd f) b

/-- Three-element moving `ℕ`-set `F'` (`none ↦ some false ↦ some true ↦ some true`). -/
private def diagF' : J ⥤ Type where
  obj _ := Option Bool
  map f := TypeCat.ofHom (stepSup^[Multiplicative.toAdd f])
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Function.iterate_add_apply stepSup (Multiplicative.toAdd g) (Multiplicative.toAdd f) x

/-- Natural inclusion `f : F ↪ F'`. -/
private def natF : diagF ⟶ diagF' where
  app _ := TypeCat.ofHom Option.some
  naturality _ _ u := by
    apply ConcreteCategory.hom_ext
    intro b
    exact (stepSup_iterate_some (Multiplicative.toAdd u) b).symm

/-- Contravariant copy `G : Jᵒᵖ ⥤ Type` (`false ↦ true`, `true ↦ true`). -/
private def diagG : Jᵒᵖ ⥤ Type where
  obj _ := Bool
  map f := TypeCat.ofHom (stepSub^[Multiplicative.toAdd f.unop])
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro b
    change stepSub^[Multiplicative.toAdd f.unop + Multiplicative.toAdd g.unop] b =
      stepSub^[Multiplicative.toAdd g.unop] (stepSub^[Multiplicative.toAdd f.unop] b)
    rw [Nat.add_comm]
    exact Function.iterate_add_apply stepSub (Multiplicative.toAdd g.unop)
      (Multiplicative.toAdd f.unop) b

/-- Contravariant copy `G' : Jᵒᵖ ⥤ Type` (`none ↦ some false ↦ some true ↦ some true`). -/
private def diagG' : Jᵒᵖ ⥤ Type where
  obj _ := Option Bool
  map f := TypeCat.ofHom (stepSup^[Multiplicative.toAdd f.unop])
  map_id _ := rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change stepSup^[Multiplicative.toAdd f.unop + Multiplicative.toAdd g.unop] x =
      stepSup^[Multiplicative.toAdd g.unop] (stepSup^[Multiplicative.toAdd f.unop] x)
    rw [Nat.add_comm]
    exact Function.iterate_add_apply stepSup (Multiplicative.toAdd g.unop)
      (Multiplicative.toAdd f.unop) x

/-- Natural inclusion `g : G ↪ G'`. -/
private def natG : diagG ⟶ diagG' where
  app _ := TypeCat.ofHom Option.some
  naturality _ _ u := by
    apply ConcreteCategory.hom_ext
    intro b
    exact (stepSup_iterate_some (Multiplicative.toAdd u.unop) b).symm

/-- Both `natF` and `natG` satisfy the printed Reedy cofibration condition `(C)` on
`printedMonoidReedy` and `printedMonoidReedy.op` (because the latching index categories are
empty). -/
private theorem natF_printed_cof : reedyCofibrations printedMonoidReedy Type natF := by
  intro j
  rw [show cofibrations Type = MorphismProperty.monomorphisms Type from rfl]
  rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
  have hEmptyL : IsEmpty (printedMonoidReedy.latchingObjects j).FullSubcategory :=
    ⟨fun a ↦ a.property (Subsingleton.elim _ _)⟩
  let l0 := latchingMap diagF printedMonoidReedy j
  let i0 := rightSieveColimitMap natF (printedMonoidReedy.latchingObjects j)
  let D0 := rightSieveDiagram diagF (printedMonoidReedy.latchingObjects j)
  let D1 := rightSieveDiagram diagF' (printedMonoidReedy.latchingObjects j)
  have hE0 : IsEmpty (colimit D0) := ⟨fun x ↦ by
    obtain ⟨a, _, _⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D0) x
    exact hEmptyL.false a⟩
  have hE1 : IsEmpty (colimit D1) := ⟨fun x ↦ by
    obtain ⟨a, _, _⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D1) x
    exact hEmptyL.false a⟩
  have hInlSurj : Function.Surjective (pushout.inl l0 i0) := by
    intro z
    obtain ⟨s, u, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (span l0 i0)) z
    cases s with
    | none => exact (hE0.false u).elim
    | some b =>
      cases b with
      | left => exact ⟨u, rfl⟩
      | right => exact (hE1.false u).elim
  intro z₁ z₂ hEq
  obtain ⟨y₁, rfl⟩ := hInlSurj z₁
  obtain ⟨y₂, rfl⟩ := hInlSurj z₂
  have h1 := types_congr_hom
    (pushout.inl_desc (natF.app j) (latchingMap diagF' printedMonoidReedy j)
      (latchingSquare natF printedMonoidReedy j)) y₁
  have h2 := types_congr_hom
    (pushout.inl_desc (natF.app j) (latchingMap diagF' printedMonoidReedy j)
      (latchingSquare natF printedMonoidReedy j)) y₂
  have hsome : some y₁ = some y₂ := h1.symm.trans (hEq.trans h2)
  exact congrArg (pushout.inl l0 i0) (Option.some.inj hsome)

private theorem natG_printed_cof : reedyCofibrations printedMonoidReedy.op Type natG := by
  intro j
  rw [show cofibrations Type = MorphismProperty.monomorphisms Type from rfl]
  rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
  have hEmptyL : IsEmpty (printedMonoidReedy.op.latchingObjects j).FullSubcategory :=
    ⟨fun a ↦ a.property (Subsingleton.elim _ _)⟩
  let l0 := latchingMap diagG printedMonoidReedy.op j
  let i0 := rightSieveColimitMap natG (printedMonoidReedy.op.latchingObjects j)
  let D0 := rightSieveDiagram diagG (printedMonoidReedy.op.latchingObjects j)
  let D1 := rightSieveDiagram diagG' (printedMonoidReedy.op.latchingObjects j)
  have hE0 : IsEmpty (colimit D0) := ⟨fun x ↦ by
    obtain ⟨a, _, _⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D0) x
    exact hEmptyL.false a⟩
  have hE1 : IsEmpty (colimit D1) := ⟨fun x ↦ by
    obtain ⟨a, _, _⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D1) x
    exact hEmptyL.false a⟩
  have hInlSurj : Function.Surjective (pushout.inl l0 i0) := by
    intro z
    obtain ⟨s, u, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit (span l0 i0)) z
    cases s with
    | none => exact (hE0.false u).elim
    | some b =>
      cases b with
      | left => exact ⟨u, rfl⟩
      | right => exact (hE1.false u).elim
  intro z₁ z₂ hEq
  obtain ⟨y₁, rfl⟩ := hInlSurj z₁
  obtain ⟨y₂, rfl⟩ := hInlSurj z₂
  have h1 := types_congr_hom
    (pushout.inl_desc (natG.app j) (latchingMap diagG' printedMonoidReedy.op j)
      (latchingSquare natG printedMonoidReedy.op j)) y₁
  have h2 := types_congr_hom
    (pushout.inl_desc (natG.app j) (latchingMap diagG' printedMonoidReedy.op j)
      (latchingSquare natG printedMonoidReedy.op j)) y₂
  have hsome : some y₁ = some y₂ := h1.symm.trans (hEq.trans h2)
  exact congrArg (pushout.inl l0 i0) (Option.some.inj hsome)

/-- Counterexample to the uncorrected printed HTT Proposition A.2.9.26 (Hub #2852):
without `HasTrivialEndomorphisms`, there is a printed Reedy category `printedMonoidReedy`,
a left Quillen bifunctor `prodBifunctor : Type ⥤ Type ⥤ Type`, and morphisms `natF`, `natG`
satisfying the printed Reedy cofibration condition `(C)` whose coend pushout-product fails
to be a cofibration (monomorphism) in `Type`. -/
theorem not_printed_coendPushoutProduct
    (P : (coendBifunctor (J := J) prodBifunctor).PushoutObjObj natF natG) :
    ¬ Cofibration P.ι := by
  intro hcof
  have hInj : Function.Injective P.ι := (mono_iff_injective P.ι).1 ((cofibration_iff P.ι).1 hcof)
  let indicator : Option Bool × Bool → Bool
    | (none, false) => true
    | _ => false
  -- Define a Boolean invariant `χ : P.pt ⟶ Bool` separating `(none, false)` in `∫(F', G)`
  -- from `(false, none)` in `∫(F, G')`.
  let χL : ((coendBifunctor prodBifunctor).obj diagF').obj diagG ⟶ Bool :=
    coendBifunctor.desc prodBifunctor diagF' diagG
      (fun _ ↦ TypeCat.ofHom indicator)
      (by
        intro i j u
        apply ConcreteCategory.hom_ext
        rintro ⟨x, b⟩
        change indicator (x, stepSub^[Multiplicative.toAdd u] b) =
          indicator (stepSup^[Multiplicative.toAdd u] x, b)
        cases hn : Multiplicative.toAdd u with
        | zero => rfl
        | succ k =>
          have hpos : 0 < k + 1 := Nat.succ_pos k
          have h1 : stepSub^[k + 1] b = true := stepSub_iterate_pos (k + 1) hpos b
          have h2 : stepSup^[k + 1] x ≠ none := stepSup_iterate_pos_ne_none (k + 1) hpos x
          rw [h1]
          cases hx : stepSup^[k + 1] x with
          | none => exact absurd hx h2
          | some _ => cases x <;> rfl)
  let χR : ((coendBifunctor prodBifunctor).obj diagF).obj diagG' ⟶ Bool :=
    coendBifunctor.desc prodBifunctor diagF diagG'
      (fun _ ↦ TypeCat.ofHom fun _ ↦ false)
      (by intro _ _ _; apply ConcreteCategory.hom_ext; intro _; rfl)
  have hχ_w : ((coendBifunctor prodBifunctor).map natF).app diagG ≫ χL =
      ((coendBifunctor prodBifunctor).obj diagF).map natG ≫ χR := by
    apply coendBifunctor.hom_ext
    intro j
    rw [← Category.assoc, coend_ι_mapLeft, Category.assoc, coendBifunctor.ι_desc,
      ← Category.assoc, coend_ι_mapRight, Category.assoc, coendBifunctor.ι_desc]
    apply ConcreteCategory.hom_ext
    rintro ⟨b₁, b₂⟩
    rfl
  let χ : P.pt ⟶ Bool := P.isPushout.desc χL χR hχ_w
  let u₁ : P.pt := P.inl (coendBifunctor.ι prodBifunctor diagF' diagG star (none, false))
  let u₂ : P.pt := P.inr (coendBifunctor.ι prodBifunctor diagF diagG' star (false, none))
  have hχ₁ : χ u₁ = true := by
    have h1 := types_congr_hom (P.isPushout.inl_desc χL χR hχ_w)
      (coendBifunctor.ι prodBifunctor diagF' diagG star (none, false))
    have h2 : χL (coendBifunctor.ι prodBifunctor diagF' diagG star (none, false)) = true :=
      types_congr_hom (coendBifunctor.ι_desc prodBifunctor diagF' diagG
        (fun _ ↦ TypeCat.ofHom indicator) _ star) (none, false)
    exact h1.trans h2
  have hχ₂ : χ u₂ = false := by
    have h1 := types_congr_hom (P.isPushout.inr_desc χL χR hχ_w)
      (coendBifunctor.ι prodBifunctor diagF diagG' star (false, none))
    have h2 : χR (coendBifunctor.ι prodBifunctor diagF diagG' star (false, none)) = false :=
      types_congr_hom (coendBifunctor.ι_desc prodBifunctor diagF diagG'
        (fun _ ↦ TypeCat.ofHom fun _ ↦ false) _ star) (false, none)
    exact h1.trans h2
  have hne : u₁ ≠ u₂ := fun h ↦ by
    have := congrArg χ h
    rw [hχ₁, hχ₂] at this
    exact Bool.noConfusion this
  -- Yet `P.ι u₁ = P.ι u₂` in `∫(F', G')` by the cowedge relation on `(none, none)` along `gen`.
  have heq : P.ι u₁ = P.ι u₂ := by
    have h1 : P.ι u₁ = coendBifunctor.ι prodBifunctor diagF' diagG' star (none, some false) := by
      have ha := types_congr_hom P.inl_ι
        (coendBifunctor.ι prodBifunctor diagF' diagG star (none, false))
      have hb := types_congr_hom
        (coend_ι_mapRight prodBifunctor diagF' natG star) (none, false)
      exact ha.trans hb
    have h2 : P.ι u₂ = coendBifunctor.ι prodBifunctor diagF' diagG' star (some false, none) := by
      have ha := types_congr_hom P.inr_ι
        (coendBifunctor.ι prodBifunctor diagF diagG' star (false, none))
      have hb := types_congr_hom
        (coend_ι_mapLeft prodBifunctor natF diagG' star) (false, none)
      exact ha.trans hb
    have hcw := types_congr_hom
      (coend_condition prodBifunctor diagF' diagG' gen) (none, none)
    exact h1.trans (hcw.trans h2.symm)
  exact hne (hInj heq)

/-- Summary theorem documenting the Hub #2852 obstruction to printed HTT Proposition A.2.9.26. -/
theorem exists_printed_coendPushoutProduct_counterexample :
    ∃ (F F' : J ⥤ Type) (G G' : Jᵒᵖ ⥤ Type) (f : F ⟶ F') (g : G ⟶ G')
      (P : (coendBifunctor (J := J) prodBifunctor).PushoutObjObj f g),
      reedyCofibrations printedMonoidReedy Type f ∧
      reedyCofibrations printedMonoidReedy.op Type g ∧
      ¬ Cofibration P.ι :=
  ⟨diagF, diagF', diagG, diagG', natF, natG,
    Functor.PushoutObjObj.ofHasPushout (coendBifunctor prodBifunctor) natF natG,
    natF_printed_cof, natG_printed_cof, not_printed_coendPushoutProduct _⟩

end SetModelAndProd

end HigherToposTheory.Examples.ReedyCoendQuillenBifunctor
