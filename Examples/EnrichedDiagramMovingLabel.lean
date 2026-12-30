module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenEquivalence
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# A moving label under literal enriched restriction

The two index categories have the types `PUnit` and `Bool` as their values.
Restriction exchanges the vertices of the target and conjugates the second
value by Boolean negation.

Ported from Book PR #1343 (box A).
-/

open CategoryTheory CategoryTheory.MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open scoped MonoidalClosed

namespace HigherToposTheory.Examples.EnrichedDiagramMovingLabel

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private def value : Bool → Type
  | false => PUnit
  | true => Bool

private def targetValue (x : ULift.{0} Bool) : Type := value (!x.down)

@[instance_reducible] private def inducedEnrichment {C : Type} (F : C → Type) :
    EnrichedCategory (Type 0) C where
  Hom x y := F x ⟶ F y
  id x := eId (Type 0) (F x)
  comp x y z := eComp (Type 0) (F x) (F y) (F z)
  id_comp x y := e_id_comp (Type 0) (F x) (F y)
  comp_id x y := e_comp_id (Type 0) (F x) (F y)
  assoc x y z w := e_assoc (Type 0) (F x) (F y) (F z) (F w)

local instance : EnrichedCategory (Type 0) Bool := inducedEnrichment value
local instance : EnrichedCategory (Type 0) (ULift.{0} Bool) := inducedEnrichment targetValue

private def image (x : Bool) : ULift.{0} Bool := ⟨!x⟩

private def rename (x : Bool) : value x ≃ targetValue (image x) :=
  match x with
  | false => Equiv.refl PUnit
  | true => ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

private def flipIndex : EnrichedFunctor (Type 0) Bool (ULift.{0} Bool) where
  obj := image
  map x y := ↾fun f ↦ ↾fun a ↦ rename y ((show value x ⟶ value y from f) ((rename x).symm a))
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro t
    apply ConcreteCategory.hom_ext (C := Type 0)
    intro a
    change rename x ((rename x).symm a) = a
    exact (rename x).apply_symm_apply a
  map_comp x y z := by
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    apply ConcreteCategory.hom_ext (C := Type 0)
    intro a
    let f' : value x ⟶ value y := f
    let g' : value y ⟶ value z := g
    change rename z (g' (f' ((rename x).symm a))) =
      rename z (g' ((rename y).symm (rename y (f' ((rename x).symm a)))))
    rw [Equiv.symm_apply_apply]

private def diagram : EnrichedFunctorCategory (Type 0) (ULift.{0} Bool) (Type 0) :=
  of {
    obj := targetValue
    map _ _ := 𝟙 _
    map_id x := Category.comp_id _
    map_comp x y z := by
      change eComp (Type 0) (targetValue x) (targetValue y) (targetValue z) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp (Type 0) (targetValue x) (targetValue y) (targetValue z)
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] }

private def label (b : Bool) : false ⟶[Type 0] true := ↾fun _ ↦ b

example (b : Bool) :
    (show PUnit ⟶ Bool from ((restriction (Type 0) flipIndex).obj diagram).toEnrichedFunctor.map
      false true (label b)) PUnit.unit = !b :=
  rfl

example :
    ((restriction (Type 0) flipIndex).obj diagram).toEnrichedFunctor.map false true (label false) ≠
      ((restriction (Type 0) flipIndex).obj diagram).toEnrichedFunctor.map false true (label true) := by
  intro h
  have he := congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) h
  exact Bool.noConfusion he

end

end HigherToposTheory.Examples.EnrichedDiagramMovingLabel
