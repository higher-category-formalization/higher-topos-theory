module

import HigherToposTheory.Chapter7.OrdinaryGroupObjectsEquivalence
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.Data.ZMod.Defs
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Nerves of monoids as simplicial objects of `AsSmall Type`

Witnesses for `HigherToposTheory.Chapter7.GroupNerves` and
`HigherToposTheory.Chapter7.OrdinaryGroupObjectsEquivalence`. For a simplicial set `X`, the
simplicial object `X ⋙ up` of `AsSmall Type` satisfies `IsOrdinaryGroupObject` exactly when `X`
satisfies `IsSetGroupObject`, because `up` preserves and reflects terminal objects and binary
products, and a binary fan of sets is a product exactly when its pairing map is bijective.

1. The nerve of the group `ℤ/2` gives a group object of `N(AsSmall Type)`. Every face fan
   `V(S) ← V([n]) → V(S′)` is a product, which exercises the face-fan clause of
   `IsOrdinaryGroupObject`.
2. The nerve of the monoid `(ℕ, +)`, which is not a group, does not: for `S = {0, 1}` and
   `S′ = {0, 2}` the face fan `V(S) ← V([2]) → V(S′)` is not a product, since no `2`-simplex has
   first edge `1` and third edge `0`.
3. HTT Example 7.2.2.2 under the printed hypothesis: for a small `C` with finite limits, through
   the cartesian monoidal structure `CartesianMonoidalCategory.ofHasFiniteProducts`; and for a
   large `C : Type (u + 1)` with `Category.{u} C` and finite limits, through the small category
   `AsSmall.{u + 1} C`, whose finite products are carried over along `AsSmall.equiv`. The large
   case applies to `C = Type u`.
-/

open CategoryTheory Limits Opposite HigherToposTheory SimplexCategory
open scoped Simplicial

universe u

namespace OrdinaryGroupObjectsEquivalenceExamples

noncomputable section

/-- Types of the lowest universe, as a small category in `Type 1`. -/
private abbrev Ty := AsSmall.{1} (Type)

private abbrev up : Type ⥤ Ty := ((AsSmall.equiv (C := Type)) : Type ≌ AsSmall.{1} Type).functor

/-- A binary fan of sets is a product exactly when its pairing map is bijective. -/
private theorem nonempty_isLimit_binaryFan_mk_iff {P A B : Type} (f : P ⟶ A) (g : P ⟶ B) :
    Nonempty (IsLimit (BinaryFan.mk f g)) ↔ Function.Bijective (fun x ↦ (f x, g x)) := by
  constructor
  · rintro ⟨l⟩
    refine ⟨fun x y h ↦ ?_, fun ab ↦ ?_⟩
    · rw [Prod.mk.injEq] at h
      have e := BinaryFan.IsLimit.hom_ext l (f := TypeCat.ofHom fun _ : PUnit ↦ x)
        (g := TypeCat.ofHom fun _ : PUnit ↦ y)
        (ConcreteCategory.hom_ext _ _ fun _ ↦ h.1) (ConcreteCategory.hom_ext _ _ fun _ ↦ h.2)
      exact ConcreteCategory.congr_hom e PUnit.unit
    · obtain ⟨m, hm₁, hm₂⟩ := BinaryFan.IsLimit.lift' l (TypeCat.ofHom fun _ : PUnit ↦ ab.1)
        (TypeCat.ofHom fun _ : PUnit ↦ ab.2)
      exact ⟨m PUnit.unit, Prod.ext (ConcreteCategory.congr_hom hm₁ PUnit.unit)
        (ConcreteCategory.congr_hom hm₂ PUnit.unit)⟩
  · intro h
    let e := Equiv.ofBijective _ h
    refine ⟨BinaryFan.IsLimit.mk _ (fun a b ↦ TypeCat.ofHom fun t ↦ e.symm (a t, b t))
      (fun a b ↦ ?_) (fun a b ↦ ?_) (fun a b m h₁ h₂ ↦ ?_)⟩
    · exact ConcreteCategory.hom_ext _ _ fun t ↦ congrArg Prod.fst (e.apply_symm_apply (a t, b t))
    · exact ConcreteCategory.hom_ext _ _ fun t ↦ congrArg Prod.snd (e.apply_symm_apply (a t, b t))
    · refine ConcreteCategory.hom_ext _ _ fun t ↦ e.injective ?_
      have e₁ := ConcreteCategory.congr_hom h₁ t
      have e₂ := ConcreteCategory.congr_hom h₂ t
      refine Eq.trans ?_ (e.apply_symm_apply (a t, b t)).symm
      exact Prod.ext e₁ e₂

/-- A face fan of `X ⋙ up` is a product exactly when the corresponding map of sets is
bijective. -/
private theorem nonempty_isLimit_faceBinaryFan_iff (X : SSet.{0}) {n : ℕ}
    (S T : Finset (Fin (n + 1))) (s : Fin (n + 1)) (h : S ∩ T = {s}) (hS : S.Nonempty)
    (hT : T.Nonempty) :
    Nonempty (IsLimit (faceBinaryFan (X ⋙ up) S T s h)) ↔ Function.Bijective
      (fun x : X _⦋n⦌ ↦ (X.map (faceInclusion S hS).op x, X.map (faceInclusion T hT).op x)) := by
  rw [faceBinaryFan_eq _ S T s h hS hT, ← nonempty_isLimit_binaryFan_mk_iff]
  constructor
  · rintro ⟨l⟩
    exact ⟨isLimitOfReflects up ((isLimitMapConeBinaryFanEquiv up _ _).symm l)⟩
  · rintro ⟨l⟩
    exact ⟨isLimitMapConeBinaryFanEquiv up _ _ (isLimitOfPreserves up l)⟩

/-- `X ⋙ up` satisfies `IsOrdinaryGroupObject` exactly when `X` satisfies `IsSetGroupObject`. -/
private theorem isOrdinaryGroupObject_comp_up_iff (X : SSet.{0}) :
    IsOrdinaryGroupObject (X ⋙ up) ↔ IsSetGroupObject X := by
  constructor
  · rintro ⟨⟨t⟩, hf⟩
    refine ⟨⟨Types.isTerminalEquivUnique _ (IsTerminal.isTerminalOfObj up _ t)⟩,
      fun n S T s hU hI hS hT ↦ ?_⟩
    exact (nonempty_isLimit_faceBinaryFan_iff X S T s hI hS hT).1 (hf n S T s hU hI)
  · rintro ⟨⟨hu⟩, hf⟩
    refine ⟨⟨IsTerminal.isTerminalObj up _ ((Types.isTerminalEquivUnique _).symm hu)⟩,
      fun n S T s hU hI ↦ ?_⟩
    have hS : S.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).1⟩
    have hT : T.Nonempty := ⟨s, (Finset.mem_inter.1 (hI ▸ Finset.mem_singleton_self s)).2⟩
    exact (nonempty_isLimit_faceBinaryFan_iff X S T s hI hS hT).2 (hf n S T s hU hI hS hT)

/-! ### 1. The nerve of `ℤ/2` -/

private abbrev zmodTwoNerve : SimplicialObject Ty :=
  nerve (SingleObj (Multiplicative (ZMod 2))) ⋙ up

private theorem isOrdinaryGroupObject_zmodTwoNerve : IsOrdinaryGroupObject zmodTwoNerve :=
  (isOrdinaryGroupObject_comp_up_iff _).2 (isSetGroupObject_nerve _)

/-- The nerve of `ℤ/2` gives a group object of `N(AsSmall Type)`. -/
private theorem isGroupObject_zmodTwoNerve : IsGroupObject (nerveSimplicialObject zmodTwoNerve) :=
  (isGroupObject_nerveSimplicialObject_iff_isOrdinaryGroupObject _).2
    isOrdinaryGroupObject_zmodTwoNerve

/-! ### 2. The nerve of `(ℕ, +)` -/

private abbrev natNerve : SSet.{0} := nerve (SingleObj (Multiplicative ℕ))

/-- No `2`-simplex of the nerve of `(ℕ, +)` has first edge `1` and third edge `0`. -/
private theorem not_surjective_natNerve : ¬ Function.Surjective
    (fun x : natNerve _⦋2⦌ ↦ (natNerve.map (δ 2).op x, natNerve.map (δ 1).op x)) := by
  intro hs
  obtain ⟨F, hF⟩ := hs (ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative ℕ))
    (X₁ := SingleObj.star (Multiplicative ℕ)) (Multiplicative.ofAdd 1),
    ComposableArrows.mk₁ (X₀ := SingleObj.star (Multiplicative ℕ))
      (X₁ := SingleObj.star (Multiplicative ℕ)) (1 : Multiplicative ℕ))
  let G : ComposableArrows (SingleObj (Multiplicative ℕ)) 2 := F
  have h₁ : @Eq (Multiplicative ℕ) (G.map' 0 1) (Multiplicative.ofAdd 1) :=
    congrArg (fun p ↦ ((p.1 : ComposableArrows (SingleObj (Multiplicative ℕ)) 1).map' 0 1 :
      Multiplicative ℕ)) hF
  have h₂ : @Eq (Multiplicative ℕ) (G.map' 0 2) 1 :=
    congrArg (fun p ↦ ((p.2 : ComposableArrows (SingleObj (Multiplicative ℕ)) 1).map' 0 1 :
      Multiplicative ℕ)) hF
  have h₃ : @Eq (Multiplicative ℕ) (G.map' 0 2)
      (@HMul.hMul (Multiplicative ℕ) (Multiplicative ℕ) _ _ (G.map' 1 2) (G.map' 0 1)) := by
    rw [G.map'_comp 0 1 2, SingleObj.comp_as_mul]
  rw [h₁, h₂] at h₃
  have h₄ := congrArg Multiplicative.toAdd h₃
  simp only [toAdd_one, toAdd_mul, toAdd_ofAdd] at h₄
  omega

/-- For `S = {0, 1}` and `S′ = {0, 2}`, the face fan `V(S) ← V([2]) → V(S′)` of the nerve of
`(ℕ, +)` is not a product in `AsSmall Type`. -/
private theorem isEmpty_isLimit_faceBinaryFan_natNerve :
    IsEmpty (IsLimit (faceBinaryFan (natNerve ⋙ up) ({0, 1} : Finset (Fin 3)) {0, 2} 0
      (by decide))) := by
  refine ⟨fun l ↦ not_surjective_natNerve ?_⟩
  have hS : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hT : ({0, 2} : Finset (Fin 3)).Nonempty := ⟨0, by decide⟩
  have hb := (nonempty_isLimit_faceBinaryFan_iff natNerve _ _ 0 (by decide) hS hT).1 ⟨l⟩
  exact ((bijective_faceInclusion_iff _ _ hS hT (δ 2) (δ 1) (Fin.strictMono_succAbove 2)
    (Fin.strictMono_succAbove 1) (by decide) (by decide)).1 hb).2

/-- The nerve of `(ℕ, +)` does not give a group object of `N(AsSmall Type)`. -/
private theorem not_isGroupObject_natNerve :
    ¬ IsGroupObject (nerveSimplicialObject (natNerve ⋙ up)) := fun h ↦
  isEmpty_isLimit_faceBinaryFan_natNerve.false
    (((isGroupObject_nerveSimplicialObject_iff_isOrdinaryGroupObject _).1 h).2 2 {0, 1} {0, 2} 0
      (by decide) (by decide)).some

/-! ### 3. The printed hypothesis: finite limits -/

/-- HTT Example 7.2.2.2 for a small category with finite limits, using the cartesian monoidal
structure given by finite products. -/
example (C : Type u) [SmallCategory C] [HasFiniteLimits C] :
    letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := C)
    SimplicialMap.IsCategoricalEquivalence
      (nerveMap (barConstruction C) ≫ (groupObjectsNerveIso (C := C)).hom) :=
  @isCategoricalEquivalence_nerveMap_barConstruction C _
    (CartesianMonoidalCategory.ofHasFiniteProducts (C := C))

/-- Finite products of a large category with finite limits, carried over to `AsSmall`. -/
private theorem hasFiniteProducts_asSmall (C : Type (u + 1)) [Category.{u} C]
    [HasFiniteLimits C] : HasFiniteProducts (AsSmall.{u + 1} C) :=
  ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence AsSmall.equiv.inverse⟩

/-- HTT Example 7.2.2.2 for a large category `C` with finite limits, through the small category
`AsSmall.{u + 1} C`: `N(Grp(AsSmall C)) ⟶ Grp(N(AsSmall C))` is a categorical equivalence. -/
private theorem isCategoricalEquivalence_asSmall (C : Type (u + 1)) [Category.{u} C]
    [HasFiniteLimits C] :
    letI := hasFiniteProducts_asSmall C
    letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := AsSmall.{u + 1} C)
    SimplicialMap.IsCategoricalEquivalence (nerveMap (barConstruction (AsSmall.{u + 1} C)) ≫
      (groupObjectsNerveIso (C := AsSmall.{u + 1} C)).hom) :=
  @isCategoricalEquivalence_nerveMap_barConstruction (AsSmall.{u + 1} C) _
    (@CartesianMonoidalCategory.ofHasFiniteProducts _ _ (hasFiniteProducts_asSmall C))

/-- The large case applies to the category of sets `Type u`. -/
example :
    letI := hasFiniteProducts_asSmall (Type u)
    letI := CartesianMonoidalCategory.ofHasFiniteProducts (C := AsSmall.{u + 1} (Type u))
    SimplicialMap.IsCategoricalEquivalence (nerveMap (barConstruction (AsSmall.{u + 1} (Type u))) ≫
      (groupObjectsNerveIso (C := AsSmall.{u + 1} (Type u))).hom) :=
  isCategoricalEquivalence_asSmall (Type u)

end

end OrdinaryGroupObjectsEquivalenceExamples
