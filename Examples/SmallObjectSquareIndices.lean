module

import HigherToposTheory.Chapter1.SmallObjectPresentableStep
import HigherToposTheory.Chapter1.SmallObjectSquareIndices
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits SmallObject Cardinal

namespace HigherToposTheory.Examples.SmallObjectSquareIndices

private abbrev liftTypes : Type ⥤ Type 1 := uliftFunctor.{1, 0}

private abbrev endpoint (_ : Unit) : Unit ⟶ Bool := ↾fun _ ↦ false

private abbrev liftedEndpoint (i : Unit) := liftTypes.map (endpoint i)

private abbrev Source := ULift.{1, 0} (Bool × Unit)
private abbrev Target := ULift.{1, 0} (Unit × Unit)

private def sourceIso : liftTypes.obj Bool ≅ Source := Equiv.toIso
  { toFun := fun b ↦ ⟨(b.down, ())⟩
    invFun := fun b ↦ ⟨b.down.1⟩
    left_inv := fun _ ↦ rfl
    right_inv := by rintro ⟨b, ⟨⟩⟩; rfl }

private def targetIso : liftTypes.obj Unit ≅ Target := Equiv.toIso
  { toFun := fun _ ↦ ⟨((), ())⟩
    invFun := fun _ ↦ ⟨()⟩
    left_inv := by rintro ⟨⟨⟩⟩; rfl
    right_inv := by rintro ⟨⟨⟩, ⟨⟩⟩; rfl }

private abbrev receivingArrow : Source ⟶ Target := ↾fun _ ↦ ⟨((), ())⟩

private def square (b : Bool) : FunctorObjIndex liftedEndpoint receivingArrow where
  i := ()
  t := ↾fun _ ↦ ⟨(b, ())⟩
  b := ↾fun _ ↦ ⟨((), ())⟩
  w := by ext

local instance : Fact (ℵ₀ : Cardinal.{1}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩

/-- The receiving arrow uses isomorphic, repackaged Boolean vertices in `Type 1`.
The two distinct squares for the lifted endpoint are bounded using the Hom sets
in `Type 0`, and the bound applies to the actual cell-attachment pushout. -/
example :
    square false ≠ square true ∧
      HasCardinalLT (FunctorObjIndex liftedEndpoint receivingArrow) (ℵ₀ : Cardinal.{1}) ∧
      IsCardinalPresentable (functorObj liftedEndpoint receivingArrow) (ℵ₀ : Cardinal.{1}) := by
  have hindex := HigherToposTheory.hasCardinalLT_smallObjectFunctorObjIndex_of_fullyFaithful
    fullyFaithfulULiftFunctor.{1, 0} (ℵ₀ : Cardinal.{1}) endpoint receivingArrow
    sourceIso targetIso
    (hasCardinalLT_of_finite Unit _ le_rfl)
    (fun _ ↦ (hasCardinalLT_iff_of_equiv TypeCat.homEquiv _).2
      (hasCardinalLT_of_finite (Unit → Bool) _ le_rfl))
    (fun _ ↦ (hasCardinalLT_iff_of_equiv TypeCat.homEquiv _).2
      (hasCardinalLT_of_finite (Bool → Unit) _ le_rfl))
  refine ⟨?_, hindex, ?_⟩
  · intro h
    exact Bool.false_ne_true (congrArg (fun a : FunctorObjIndex liftedEndpoint receivingArrow ↦
      (a.t ⟨()⟩).down.1) h)
  · have finitePresentable (T : Type 1) [Finite T] :
        IsCardinalPresentable T (ℵ₀ : Cardinal.{1}) :=
      (Types.isCardinalPresentable_iff _).2 (hasCardinalLT_of_finite _ _ le_rfl)
    let : IsCardinalPresentable Source (ℵ₀ : Cardinal.{1}) := finitePresentable Source
    exact HigherToposTheory.isCardinalPresentable_smallObjectFunctorObj_of_small ℵ₀
      liftedEndpoint receivingArrow (fun _ ↦ finitePresentable (ULift Unit))
      (fun _ ↦ finitePresentable (ULift Bool)) hindex

end HigherToposTheory.Examples.SmallObjectSquareIndices
