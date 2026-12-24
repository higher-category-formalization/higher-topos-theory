module

import HigherToposTheory.Chapter1.ReedyModelStructure
import HigherToposTheory.Chapter1.ReedySimplexCategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Concrete example for HTT Proposition A.2.9.19

On the simplex category `SimplexCategory` with its Book Reedy structure
`simplexReedyCategory` (surjections as left maps, injections as right maps), every
distinguished endomorphism is the identity (`simplexReedyCategory_hasTrivialEndomorphisms`,
an instance of `hasTrivialEndomorphisms_toBookReedyCategory`). Equipping `Type` with the
`(mono, epi, ⊤)` model structure, we instantiate the Reedy model structure on cosimplicial
sets `SimplexCategory ⥤ Type` and simplicial sets `SimplexCategoryᵒᵖ ⥤ Type`, show that the
inclusion of the empty diagram into the genuinely moving (nonconstant) representable
`coyoneda.obj (op [0])` is a Reedy cofibration, and apply `exists_reedyModelCategory` to get
a model structure whose cofibrations are exactly the Reedy cofibrations `(C)` and which
contains this inclusion.
-/

namespace HigherToposTheory.Examples.ReedyModelStructure

open CategoryTheory Limits Opposite HomotopicalAlgebra HigherToposTheory
open HigherToposTheory.ReedyCategory

section SetModel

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

/-- The Reedy model structure on cosimplicial sets `SimplexCategory ⥤ Type` from
HTT Proposition A.2.9.19. -/
@[instance_reducible]
noncomputable def cosimplicialReedyModel :
    letI := reedyCategoryWithCofibrations simplexReedyCategory Type
    letI := reedyCategoryWithFibrations simplexReedyCategory Type
    letI := reedyCategoryWithWeakEquivalences SimplexCategory Type
    ModelCategory (SimplexCategory ⥤ Type) :=
  reedyModelCategory simplexReedyCategory Type simplexReedyCategory_hasTrivialEndomorphisms

/-- The Reedy model structure on simplicial sets `SimplexCategoryᵒᵖ ⥤ Type` from
HTT Proposition A.2.9.19. -/
@[instance_reducible]
noncomputable def simplicialReedyModel :
    letI := reedyCategoryWithCofibrations simplexReedyCategory.op Type
    letI := reedyCategoryWithFibrations simplexReedyCategory.op Type
    letI := reedyCategoryWithWeakEquivalences SimplexCategoryᵒᵖ Type
    ModelCategory (SimplexCategoryᵒᵖ ⥤ Type) :=
  reedyModelCategory simplexReedyCategory.op Type simplexReedyCategory_hasTrivialEndomorphisms.op

set_option backward.isDefEq.respectTransparency false in
/-- Every representable cosimplicial set `coyoneda.obj (op k)` has injective latching maps
in `SimplexCategory ⥤ Type`. -/
theorem latchingMap_coyoneda_injective (k n : SimplexCategory) :
    Function.Injective (latchingMap (coyoneda.obj (op k)) simplexReedyCategory n) := by
  let D := rightSieveDiagram (coyoneda.obj (op k)) (simplexReedyCategory.latchingObjects n)
  intro x₁ x₂ hEq
  obtain ⟨a₁, u₁, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x₁
  obtain ⟨a₂, u₂, rfl⟩ := Types.jointly_surjective_of_isColimit (colimit.isColimit D) x₂
  have hu : u₁ ≫ a₁.obj.hom.hom = u₂ ≫ a₂.obj.hom.hom := by
    have h1 := types_congr_hom
      (latchingMap_ι (coyoneda.obj (op k)) simplexReedyCategory n a₁) u₁
    have h2 := types_congr_hom
      (latchingMap_ι (coyoneda.obj (op k)) simplexReedyCategory n a₂) u₂
    exact h1.symm.trans (hEq.trans h2)
  obtain ⟨d⟩ := simplexReedyCategory.factorizationSystem.hasFactorization.nonempty_mapFactorizationData
    (u₁ ≫ a₁.obj.hom.hom)
  have liftTo : ∀ (a : (simplexReedyCategory.latchingObjects n).FullSubcategory)
      (u : k ⟶ a.obj.left.obj) (hfac : u ≫ a.obj.hom.hom = u₁ ≫ a₁.obj.hom.hom),
      ∃ j : d.Z ⟶ a.obj.left.obj,
        simplexReedyCategory.right j ∧ d.i ≫ j = u ∧ j ≫ a.obj.hom.hom = d.p := by
    intro a u hfac
    have hsq' : CommSq u d.i a.obj.hom.hom d.p := ⟨by rw [hfac, d.fac]⟩
    have hL : HasUniqueLiftingProperty d.i a.obj.hom.hom :=
      (simplexReedyCategory.factorizationSystem.left_iff d.i).1 d.hi a.obj.hom.hom a.obj.hom.property
    obtain ⟨l, ⟨hl1, hl2⟩, _⟩ := hasUniqueLiftingProperty_iff.1 hL hsq'
    have hright : simplexReedyCategory.right l := by
      rw [simplexReedyCategory_right_iff]
      intro x y hxy
      exact (simplexReedyCategory_right_iff d.p).1 d.hp (by
        have := congrArg a.obj.hom.hom.toOrderHom hxy
        simpa only [← hl2, SimplexCategory.comp_toOrderHom, OrderHom.comp_coe,
          Function.comp_apply] using this)
    exact ⟨l, hright, hl1, hl2⟩
  obtain ⟨j₁, hj₁r, hj₁u, hj₁p⟩ := liftTo a₁ u₁ rfl
  obtain ⟨j₂, hj₂r, hj₂u, hj₂p⟩ := liftTo a₂ u₂ hu.symm
  have hd_ne : d.Z ≠ n := by
    intro hEqn
    have hlt := SimplexCategory.reedyStructure.deg_lt_of_reedyStep
      (reedyStep_iff.2 ⟨a₁.property, Or.inl ⟨a₁.obj.hom.hom, a₁.obj.hom.property⟩⟩)
    have hle := SimplexCategory.reedyStructure.le₂ j₁ hj₁r
    rw [hEqn] at hle
    exact not_lt_of_ge hle hlt
  let a₀ : (simplexReedyCategory.latchingObjects n).FullSubcategory :=
    ⟨Over.mk (⟨d.p, d.hp⟩ : (⟨d.Z⟩ : WideSubcategory simplexReedyCategory.right) ⟶ ⟨n⟩), hd_ne⟩
  let m₁ : a₀ ⟶ a₁ := ObjectProperty.homMk
    (Over.homMk ⟨j₁, hj₁r⟩ (by
      show (⟨j₁ ≫ a₁.obj.hom.hom, _⟩ : (⟨d.Z⟩ : WideSubcategory simplexReedyCategory.right) ⟶ ⟨n⟩) =
        ⟨d.p, d.hp⟩
      simp only [hj₁p]))
  let m₂ : a₀ ⟶ a₂ := ObjectProperty.homMk
    (Over.homMk ⟨j₂, hj₂r⟩ (by
      show (⟨j₂ ≫ a₂.obj.hom.hom, _⟩ : (⟨d.Z⟩ : WideSubcategory simplexReedyCategory.right) ⟶ ⟨n⟩) =
        ⟨d.p, d.hp⟩
      simp only [hj₂p]))
  have hι₁ := types_congr_hom (colimit.w D m₁) d.i
  have hι₂ := types_congr_hom (colimit.w D m₂) d.i
  change colimit.ι D a₁ (d.i ≫ j₁) = colimit.ι D a₀ d.i at hι₁
  change colimit.ι D a₂ (d.i ≫ j₂) = colimit.ι D a₀ d.i at hι₂
  rw [hj₁u] at hι₁
  rw [hj₂u] at hι₂
  exact hι₁.trans hι₂.symm

/-- A genuinely moving (nonconstant) cosimplicial set: the tautological representable
`y₀([n]) = Hom([0], [n])`. -/
def movingCosimplicial : SimplexCategory ⥤ Type :=
  coyoneda.obj (op (SimplexCategory.mk 0))

/-- `movingCosimplicial` is genuinely moving (nonconstant): the two face maps
`δ 0, δ 1 : [0] ⟶ [1]` send `𝟙 [0]` to distinct elements. -/
theorem movingCosimplicial_nonconstant :
    movingCosimplicial.map (SimplexCategory.δ (0 : Fin 2)) (𝟙 (SimplexCategory.mk 0)) ≠
      movingCosimplicial.map (SimplexCategory.δ (1 : Fin 2)) (𝟙 (SimplexCategory.mk 0)) := by
  intro h
  have h0 := congrArg (fun f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 1 ↦ f.toOrderHom 0) h
  change (1 : Fin 2) = (0 : Fin 2) at h0
  exact absurd h0 (by decide)

/-- The canonical inclusion `∅ ⟶ movingCosimplicial` in `SimplexCategory ⥤ Type`. -/
def movingInclusion : (Functor.const SimplexCategory).obj PEmpty ⟶ movingCosimplicial where
  app _ := TypeCat.ofHom PEmpty.elim
  naturality _ _ _ := by ext x; exact x.elim

/-- `movingInclusion` is a Reedy cofibration in the Reedy model structure on
`SimplexCategory ⥤ Type` (HTT Proposition A.2.9.19). -/
theorem movingInclusion_isReedyCofibration :
    letI := reedyCategoryWithCofibrations simplexReedyCategory Type
    Cofibration movingInclusion := by
  let : CategoryWithCofibrations (SimplexCategory ⥤ Type) :=
    reedyCategoryWithCofibrations simplexReedyCategory Type
  rw [cofibration_iff]
  intro n
  rw [show cofibrations Type = MorphismProperty.monomorphisms Type from rfl]
  rw [MorphismProperty.monomorphisms.iff, mono_iff_injective]
  let l0 := latchingMap ((Functor.const SimplexCategory).obj PEmpty) simplexReedyCategory n
  let i0 := rightSieveColimitMap movingInclusion (simplexReedyCategory.latchingObjects n)
  let D0 := rightSieveDiagram ((Functor.const SimplexCategory).obj PEmpty)
    (simplexReedyCategory.latchingObjects n)
  let D1 := rightSieveDiagram movingCosimplicial (simplexReedyCategory.latchingObjects n)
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
  have hL : latchingMap movingCosimplicial simplexReedyCategory n y₁ =
      latchingMap movingCosimplicial simplexReedyCategory n y₂ := by
    have h1 := types_congr_hom
      (pushout.inr_desc (movingInclusion.app n)
        (latchingMap movingCosimplicial simplexReedyCategory n)
        (latchingSquare movingInclusion simplexReedyCategory n)) y₁
    have h2 := types_congr_hom
      (pushout.inr_desc (movingInclusion.app n)
        (latchingMap movingCosimplicial simplexReedyCategory n)
        (latchingSquare movingInclusion simplexReedyCategory n)) y₂
    exact h1.symm.trans (hEq.trans h2)
  exact congrArg (pushout.inr l0 i0) (latchingMap_coyoneda_injective (SimplexCategory.mk 0) n hL)

/-- Applying HTT Proposition A.2.9.19 (`exists_reedyModelCategory`) to `SimplexCategory ⥤ Type`
yields a model structure whose cofibrations are exactly the maps satisfying the Reedy
latching condition `(C)`, and in which the moving inclusion `movingInclusion` is a
cofibration. -/
theorem cosimplicial_reedy_model_witness :
    ∃ M : ModelCategory (SimplexCategory ⥤ Type), letI := M
      (∀ ⦃X Y : SimplexCategory ⥤ Type⦄ (φ : X ⟶ Y),
        Cofibration φ ↔ ∀ n : SimplexCategory,
          Cofibration (relativeLatchingMap φ simplexReedyCategory n)) ∧
      Cofibration movingInclusion := by
  obtain ⟨M, hC, _, _, _, _⟩ :=
    exists_reedyModelCategory simplexReedyCategory Type simplexReedyCategory_hasTrivialEndomorphisms
  let : ModelCategory (SimplexCategory ⥤ Type) := M
  refine ⟨M, hC, (hC movingInclusion).2 fun n ↦ ?_⟩
  have h : reedyCofibrations simplexReedyCategory Type movingInclusion := by
    let : CategoryWithCofibrations (SimplexCategory ⥤ Type) :=
      reedyCategoryWithCofibrations simplexReedyCategory Type
    exact (cofibration_iff movingInclusion).1 movingInclusion_isReedyCofibration
  exact (cofibration_iff _).2 (h n)

end SetModel

end HigherToposTheory.Examples.ReedyModelStructure
