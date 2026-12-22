module

import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
The two-object full enriched subcategory of types on the unit and booleans has
two distinct arrows from the first object to the second. Both the tensor and
the cotensor act on this enriched hom with a two-element parameter.
-/

open CategoryTheory Category MonoidalCategory BraidedCategory HigherToposTheory
open scoped MonoidalClosed

namespace HigherToposTheory.EnrichedDiagramModelCompatibilityExample

open EnrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private def value : Bool → Type
  | false => PUnit
  | true => Bool

local instance : EnrichedCategory (Type 0) Bool where
  Hom x y := value x ⟶ value y
  id x := eId (Type 0) (value x)
  comp x y z := eComp (Type 0) (value x) (value y) (value z)
  id_comp x y := e_id_comp (Type 0) (value x) (value y)
  comp_id x y := e_comp_id (Type 0) (value x) (value y)
  assoc x y z w := e_assoc (Type 0) (value x) (value y) (value z) (value w)

private def diagram : EnrichedFunctorCategory (Type 0) Bool (Type 0) :=
  of {
    obj := value
    map _ _ := 𝟙 _
    map_id x := comp_id _
    map_comp x y z := by
      change eComp (Type 0) (value x) (value y) (value z) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp (Type 0) (value x) (value y) (value z)
      rw [comp_id, tensorHom_id, id_whiskerRight, id_comp] }

private def tensors : EnrichedTensors (Type 0) (Type 0) where
  tensor X K := X × K
  unit _ _ := ↾fun k ↦ ↾fun x ↦ (x, k)
  represents X Y K L := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ ↾fun l ↦ ↾fun (x, k) ↦ (show X ⟶ Y from g (k, l)) x,
      ?_, ?_⟩
    · intro f
      apply ConcreteCategory.hom_ext
      intro l
      apply ConcreteCategory.hom_ext (C := Type 0) (X := X × K) (Y := Y)
      rintro ⟨x, k⟩
      rfl
    · intro g
      apply ConcreteCategory.hom_ext
      rintro ⟨k, l⟩
      apply ConcreteCategory.hom_ext (C := Type 0) (X := X) (Y := Y)
      intro x
      rfl

private def cotensors : EnrichedCotensors (Type 0) (Type 0) where
  cotensor Y K := K ⟶ Y
  counit _ _ := ↾fun k ↦ ↾fun f ↦ f k
  represents Y X K L := by
    refine Function.bijective_iff_has_inverse.mpr ⟨fun g ↦ ↾fun l ↦ ↾fun x ↦ ↾fun k ↦ (show X ⟶ Y from g (l, k)) x,
      ?_, ?_⟩
    · intro f
      apply ConcreteCategory.hom_ext
      intro l
      apply ConcreteCategory.hom_ext (C := Type 0) (X := X) (Y := K ⟶ Y)
      intro x
      apply ConcreteCategory.hom_ext (C := Type 0) (X := K) (Y := Y)
      intro k
      rfl
    · intro g
      apply ConcreteCategory.hom_ext
      rintro ⟨l, k⟩
      apply ConcreteCategory.hom_ext (C := Type 0) (X := X) (Y := Y)
      intro x
      rfl

private def label (b : Bool) : false ⟶[Type 0] true := ↾fun _ ↦ b

/-- Tensoring carries each of the two arrows to the corresponding labelled
arrow and leaves the parameter coordinate in place. -/
example (b k : Bool) :
    (show (PUnit × Bool) ⟶ (Bool × Bool) from
      (pointwiseDiagramTensor tensors diagram Bool).toEnrichedFunctor.map false true (label b))
        (PUnit.unit, k) = (b, k) := by
  have eq := pointwiseTensor_map_transpose tensors diagram Bool false true
  exact congrArg (fun t : (Bool × (PUnit ⟶ Bool)) ⟶ (PUnit ⟶ (Bool × Bool)) ↦
    t (k, label b) PUnit.unit) eq

/-- Cotensoring carries the two arrows to two different constant functions of the parameter. -/
example (b k : Bool) :
    (show (Bool ⟶ PUnit) ⟶ (Bool ⟶ Bool) from
      (pointwiseCotensor cotensors diagram Bool).toEnrichedFunctor.map false true (label b))
        (↾fun _ ↦ PUnit.unit) k = b := by
  have eq := pointwiseCotensor_map_transpose cotensors diagram Bool false true
  exact congrArg (fun t : (Bool × (PUnit ⟶ Bool)) ⟶ ((Bool ⟶ PUnit) ⟶ Bool) ↦
    t (k, label b) (↾fun _ ↦ PUnit.unit)) eq

end

end HigherToposTheory.EnrichedDiagramModelCompatibilityExample
