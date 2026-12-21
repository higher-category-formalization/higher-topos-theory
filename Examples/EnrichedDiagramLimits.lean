module

import HigherToposTheory.Chapter1.EnrichedDiagramLimits
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
A diagram of types on the walking arrow whose two values differ and whose
action sends the unique element at the source to false at the target.
-/

open CategoryTheory Limits MonoidalCategory HigherToposTheory

namespace HigherToposTheory.EnrichedDiagramLimitsExample

open EnrichedFunctorCategory
open scoped MonoidalClosed

noncomputable section

local instance : EnrichedCategory (Type 0) Bool := enrichedCategoryTypeOfCategory Bool

private def value : Bool → Type
  | false => PUnit
  | true => Bool

private def action : ∀ {x y : Bool}, (x ⟶ y) → value x → value y
  | false, false, _ => id
  | false, true, _ => fun _ ↦ false
  | true, false, f => False.elim ((by decide : ¬ true ≤ false) (leOfHom f))
  | true, true, _ => id

private def diagram : EnrichedFunctorCategory (Type 0) Bool (Type 0) :=
  of {
    obj := value
    map x y := ↾fun f ↦ ↾action f
    map_id x := by cases x <;> rfl
    map_comp x y z := by
      ext ⟨f, g⟩
      cases x <;> cases y <;> cases z <;> first
      | rfl
      | exact False.elim ((by decide : ¬ true ≤ false) (leOfHom f)) }

private def arrow : false ⟶ true := homOfLE (by decide)

/-- A nonconstant enriched diagram whose nonidentity index arrow has its specified action. -/
example :
    let f : PUnit ⟶ Bool := (diagram.toEnrichedFunctor.map false true) arrow
    f PUnit.unit = false := rfl

private instance (X : Type) : (eCoyoneda (Type 0) X).IsRightAdjoint := by
  change (coyoneda.obj (Opposite.op X)).IsRightAdjoint
  exact (Types.tensorProductAdjunction X).isRightAdjoint

private instance : Enriched.HasConicalLimitsOfShape (Discrete Bool) (Type 0) (Type 0) where
  hasConicalLimit _ := {}

/-- The product of two copies of the nonconstant diagram evaluates to a product
of its values at the target of the index arrow. -/
example :
    letI := hasLimitsOfShape_of_hasConicalLimits (V := Type 0) (C := Bool) (A := Type 0)
      (J := Discrete Bool)
    Nonempty ((evaluation true).obj (∏ᶜ fun _ : Bool ↦ diagram) ≅ (Bool → Bool)) := by
  let := hasLimitsOfShape_of_hasConicalLimits (V := Type 0) (C := Bool) (A := Type 0)
    (J := Discrete Bool)
  let := evaluation_preservesLimitsOfShape (V := Type 0) (A := Type 0)
    (J := Discrete Bool) true
  exact ⟨PreservesProduct.iso (evaluation true) (fun _ : Bool ↦ diagram) ≪≫
    Types.productIso (fun _ : Bool ↦ Bool)⟩

end

end HigherToposTheory.EnrichedDiagramLimitsExample
