module

import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCartesianColimits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-! Moving witness for `κ'`-filtered and general colimit preservation of `X ⊗ ·` and `· ⊗ X` on
the continuous presheaf enlargement of `Type 0` in `Type 1`. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.PresentableUniverseCartesian
open HigherToposTheory.PresentableUniverseCartesianColimits

namespace HigherToposTheory.Examples.PresentableUniverseCartesianColimits

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

local instance : CartesianMonoidalCategory Enlarged :=
  cartesianMonoidalCategory_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

local instance : BraidedCategory Enlarged :=
  braidedCategory_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

private theorem type0_preservesColimits_tensorLeft (A : Type 0) :
    PreservesColimitsOfSize.{0, 0} (tensorLeft A) :=
  (Types.tensorProductAdjunction A).leftAdjoint_preservesColimits

/-- Unconditional `ℵ₀`-filtered preservation on `ℕ` (a non-trivial filtered poset) and full
`Type 1`-small colimit preservation of `X ⊗ ·` and `· ⊗ X` for every `X : Enlarged`. -/
theorem typeEnlargement_tensor_colimit_data (X : Enlarged) :
    PreservesColimitsOfShape ℕ (tensorLeft X) ∧
      PreservesColimitsOfShape ℕ (tensorRight X) ∧
      PreservesColimitsOfSize.{1, 1} (tensorLeft X) ∧
      PreservesColimitsOfSize.{1, 1} (tensorRight X) ∧
      PreservesColimit (Functor.empty.{0} Enlarged) (tensorLeft X) ∧
      PreservesColimit (Functor.empty.{0} Enlarged) (tensorRight X) := by
  have : IsCardinalFiltered ℕ Cardinal.aleph0 :=
    (isCardinalFiltered_aleph0_iff.{0} ℕ).2 inferInstance
  exact
    ⟨preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered_small.{0, 0}
        (Type 0) Cardinal.aleph0 X ℕ,
     preservesColimitsOfShape_tensorRight_of_isCardinalFiltered_small.{0, 0}
        (Type 0) Cardinal.aleph0 X ℕ,
     preservesColimitsOfSize_tensorLeft.{0, 0}
        (Type 0) Cardinal.aleph0 type0_preservesColimits_tensorLeft X,
     preservesColimitsOfSize_tensorRight.{0, 0}
        (Type 0) Cardinal.aleph0 type0_preservesColimits_tensorLeft X,
     preservesColimit_empty_tensorLeft.{0, 0}
        (Type 0) Cardinal.aleph0 type0_preservesColimits_tensorLeft X,
     preservesColimit_empty_tensorRight.{0, 0}
        (Type 0) Cardinal.aleph0 type0_preservesColimits_tensorLeft X⟩

private def finChain : ℕ ⥤ Type 0 where
  obj n := Fin (n + 1)
  map f := ↾Fin.castLE (Nat.succ_le_succ f.le)
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The tensor with `J.obj Bool` preserves the filtered colimit of the chain
`Fin 1 → Fin 2 → Fin 3 → ⋯`, whose first arrow in the enlargement is noninvertible. -/
theorem finChain_tensor_colimit_witness :
    ¬ IsIso (J.map (finChain.map (homOfLE (Nat.zero_le 1)))) ∧
      PreservesColimit (finChain ⋙ J) (tensorLeft (J.obj Bool)) := by
  constructor
  · intro h
    let ff := fullyFaithful_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0
    let := ff.full
    let := ff.faithful
    have hi := isIso_of_reflects_iso (finChain.map (homOfLE (Nat.zero_le 1))) J
    obtain ⟨a, ha⟩ := ((isIso_iff_bijective _).1 hi).2 (1 : Fin 2)
    have hzero : a.val = 0 := Nat.lt_one_iff.mp a.isLt
    have hval := congrArg Fin.val ha
    change a.val = 1 at hval
    omega
  · let : IsCardinalFiltered ℕ Cardinal.aleph0 :=
      (isCardinalFiltered_aleph0_iff.{0} ℕ).2 inferInstance
    let := preservesColimitsOfShape_tensorLeft_of_isCardinalFiltered_small.{0, 0}
      (Type 0) Cardinal.aleph0 (J.obj Bool) ℕ
    infer_instance

/-- Concrete moving binary-coproduct witness on `Bool` and `PUnit`:
for `X = J.obj Bool`, the distributivity comparison
`dist : (X ⊗ J.obj PUnit) ⨿ (X ⊗ J.obj PUnit) ⟶ X ⊗ (J.obj PUnit ⨿ J.obj PUnit)`
is an isomorphism, and its two coproduct injections `coprod.inl ≫ dist` and `coprod.inr ≫ dist`
are genuinely distinct morphisms (witnessed via the two distinct sections of `Bool`). -/
theorem bool_coproduct_distributivity_witness :
    letI : HasColimitsOfSize.{1, 1} Enlarged :=
      letI : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
        ⟨Cardinal.IsRegular.lift Fact.out⟩
      letI := isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0
      inferInstance
    letI : HasBinaryCoproducts Enlarged := hasBinaryCoproducts_of_hasColimitsOfSize
    let X : Enlarged := J.obj Bool
    let Y : Enlarged := J.obj PUnit
    let dist : (X ⊗ Y) ⨿ (X ⊗ Y) ⟶ X ⊗ (Y ⨿ Y) :=
      coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr)
    IsIso dist ∧ (coprod.inl ≫ dist ≠ coprod.inr ≫ dist) := by
  dsimp only
  let : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
    ⟨Cardinal.IsRegular.lift Fact.out⟩
  let := isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0
  let : HasBinaryCoproducts Enlarged := hasBinaryCoproducts_of_hasColimitsOfSize
  let X : Enlarged := J.obj Bool
  let Y : Enlarged := J.obj PUnit
  let dist : (X ⊗ Y) ⨿ (X ⊗ Y) ⟶ X ⊗ (Y ⨿ Y) :=
    coprod.desc (X ◁ coprod.inl) (X ◁ coprod.inr)
  have hPres : PreservesColimitsOfSize.{1, 1} (tensorLeft X) :=
    preservesColimitsOfSize_tensorLeft.{0, 0}
      (Type 0) Cardinal.aleph0 type0_preservesColimits_tensorLeft X
  have hPresPair : PreservesColimitsOfShape (Discrete WalkingPair) (tensorLeft X) :=
    preservesColimitsOfShape_of_equiv
      (AsSmall.equiv.{0, 0, 1} (C := Discrete WalkingPair)).symm (tensorLeft X)
  have hIso : IsIso dist := by
    have heq : dist = (PreservesColimitPair.iso (tensorLeft X) Y Y).hom := rfl
    rw [heq]
    infer_instance
  refine ⟨hIso, fun hEq ↦ ?_⟩
  rw [coprod.inl_desc, coprod.inr_desc] at hEq
  let t : PUnit ⟶ Bool := ↾fun _ ↦ true
  let f : PUnit ⟶ Bool := ↾fun _ ↦ false
  have hInlNe : (coprod.inl : Y ⟶ Y ⨿ Y) ≠ coprod.inr := by
    intro h
    have hcomp := congrArg (· ≫ coprod.desc (J.map t) (J.map f)) h
    rw [coprod.inl_desc, coprod.inr_desc] at hcomp
    have e := (fullyFaithful_toContinuousPresheaves.{0, 1} (Type 0) Cardinal.aleph0).map_injective hcomp
    exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)
  have hSec : CartesianMonoidalCategory.lift (J.map t) (𝟙 Y) ≫ (X ◁ coprod.inl) =
      CartesianMonoidalCategory.lift (J.map t) (𝟙 Y) ≫ (X ◁ coprod.inr) :=
    congrArg (CartesianMonoidalCategory.lift (J.map t) (𝟙 Y) ≫ ·) hEq
  have hSnd := congrArg (· ≫ CartesianMonoidalCategory.snd X (Y ⨿ Y)) hSec
  simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd] at hSnd
  rw [← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp,
    ← Category.assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp] at hSnd
  exact hInlNe hSnd

section SymbolicA4Interface

open scoped HigherToposTheory.PresentableUniverseCartesian.EnlargedInstances

universe w v u

example (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable C κ] [CartesianMonoidalCategory C]
    [ModelCategory (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory]
    (hC : ∀ A : C, PreservesColimitsOfSize.{w, w} (tensorLeft A))
    (X : (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)
    (hpp : PushoutProductModelAxiom
      (curriedTensor (isContinuous.{w, max (w + 1) v} C κ).FullSubcategory)) :
    PreservesColimitsOfShape WalkingSpan (tensorLeft X) ∧
      PreservesColimitsOfShape WalkingSpan (tensorRight X) := by
  obtain ⟨hLeft, hRight, _⟩ :=
    isLeftQuillenBifunctor_curriedTensor_of_pushoutProduct.{w, v} C κ hC hpp
  let : PreservesColimits (tensorLeft X) := hLeft X
  let : PreservesColimits (tensorRight X) := hRight X
  let e := (AsSmall.equiv.{0, 0, max (w + 1) v} (C := WalkingSpan)).symm
  exact ⟨preservesColimitsOfShape_of_equiv e (tensorLeft X),
    preservesColimitsOfShape_of_equiv e (tensorRight X)⟩

end SymbolicA4Interface

end

end HigherToposTheory.Examples.PresentableUniverseCartesianColimits
