module

import HigherToposTheory.Chapter1.LocallyFibrantRepresentedKan
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# A genuine noncommuting cone/cocone variance regression

The same endomorphism of the constant Boolean diagram, applied to Boolean negation,
returns false by postcomposition and true by precomposition. This goes through
both enriched Kan transformations. It does not model every hypothesis of the remark.
-/

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open scoped MonoidalClosed

namespace HigherToposTheory.Examples.LocallyFibrantRepresentedKan

noncomputable section

local instance : EnrichedCategory (Type 0) PUnit.{1} :=
  conicalPointEnrichment CartesianMonoidalCategory.isTerminalTensorUnit

private abbrev diagram :=
  conicalConstantDiagram (W := Type 0) (J := PUnit.{1}) (Bool : Type 0)

private def constantFalse : Bool ⟶ Bool := ↾fun _ ↦ false
private def negation : Bool ⟶ Bool := ↾Bool.not

/-- A nonidentity *original* map of diagrams; the same map is used as cone or cocone. -/
private def witness : diagram ⟶ diagram := homOfOrdinaryComponents
  (V := Type 0) (C := PUnit.{1}) (A := Type 0) (F := diagram) (G := diagram)
  (fun _ ↦ constantFalse) (by intro x y; rfl)

private theorem component_witness : component witness PUnit.unit = constantFalse := by
  unfold witness
  apply component_homOfOrdinaryComponents (V := Type 0) (C := PUnit.{1}) (A := Type 0)
    (F := diagram) (G := diagram)

private abbrev representedPost :=
  component (representedHomKanTransformation (f := conicalIndexToPoint (W := Type 0) (J := PUnit.{1}))
    (G := conicalPointDiagram (W := Type 0) (Bool : Type 0)) Bool witness) PUnit.unit

private abbrev representedPre :=
  component (representedHomKanTransformation
    (f := conicalIndexToPoint (W := Type 0) (J := (PUnit.{1})ᵒᵖ))
    (G := conicalPointDiagram (W := Type 0) (op (Bool : Type 0)))
    (op (Bool : Type 0)) (oppositeConicalCocone (P := diagram) (a := Bool) witness)) (op PUnit.unit)

private def atFalse (g : Bool ⟶ Bool) : Bool := g false

theorem representedVariance :
    atFalse (representedPost negation) = false ∧ atFalse (representedPre negation) = true := by
  unfold representedPost representedPre
  rw [representedConicalCone_leg (W := Type 0) (P := diagram) (a := Bool) witness Bool PUnit.unit,
    representedConicalCocone_leg (W := Type 0) (P := diagram) (a := Bool) witness Bool PUnit.unit,
    component_witness]
  exact ⟨rfl, rfl⟩

namespace WithoutTerminal

/-- A one-object category with all Boolean endomorphisms as its endomorphism monoid. -/
private inductive EndBool where
  | vertex

private instance : Category EndBool where
  Hom _ _ := Bool → Bool
  id _ := id
  comp f g := g ∘ f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

private instance : EnrichedOrdinaryCategory (Type 0) EndBool where
  toEnrichedCategory := enrichedCategoryTypeOfCategory EndBool
  homEquiv := { toFun := fun f ↦ ↾fun _ ↦ f
                invFun := fun g ↦ g PUnit.unit
                left_inv := fun _ ↦ rfl
                right_inv := fun g ↦ by ext x; cases x; rfl }
  homEquiv_id _ := rfl
  homEquiv_comp _ _ := rfl

theorem noTerminalObject (a : EndBool) : ¬ Nonempty (Limits.IsTerminal a) := by
  rintro ⟨h⟩
  let f : a ⟶ a := fun _ ↦ false
  let g : a ⟶ a := fun _ ↦ true
  have e : f = g := h.hom_ext _ _
  exact Bool.noConfusion (congrFun e false)

private abbrev object := EndBool.vertex
private abbrev constDiagram := conicalConstantDiagram (W := Type 0) (J := PUnit.{1}) object
private def collapse : constDiagram ⟶ constDiagram := homOfOrdinaryComponents
  (V := Type 0) (C := PUnit.{1}) (A := EndBool) (F := constDiagram) (G := constDiagram)
  (fun _ _ ↦ false) (by intro x y; rfl)

private def evalFalse (f : Bool → Bool) := f false

/-- The two variances still operate on the real component in a coefficient
category which cannot support any Quillen model structure (no terminal object). -/
theorem nonModelReceiverVariance :
    evalFalse ((component (representedHomKanTransformation
      (f := conicalIndexToPoint (W := Type 0) (J := PUnit.{1}))
      (G := conicalPointDiagram (W := Type 0) object) object collapse) PUnit.unit) Bool.not) = false ∧
    evalFalse ((component (representedHomKanTransformation
      (f := conicalIndexToPoint (W := Type 0) (J := (PUnit.{1})ᵒᵖ))
      (G := conicalPointDiagram (W := Type 0) (op object))
      (op object) (oppositeConicalCocone (P := constDiagram) (a := object) collapse))
      (op PUnit.unit)) Bool.not) = true := by
  rw [representedConicalCone_leg (W := Type 0) (P := constDiagram) (a := object) collapse object PUnit.unit,
    representedConicalCocone_leg (W := Type 0) (P := constDiagram) (a := object) collapse object PUnit.unit]
  have hc : component collapse PUnit.unit = (fun _ : Bool ↦ false) := by
    unfold collapse
    apply component_homOfOrdinaryComponents (V := Type 0) (C := PUnit.{1})
      (A := EndBool) (F := constDiagram) (G := constDiagram)
  rw [hc]
  exact ⟨rfl, rfl⟩

end WithoutTerminal
end
end HigherToposTheory.Examples.LocallyFibrantRepresentedKan