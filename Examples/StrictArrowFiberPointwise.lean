module

import HigherToposTheory.Chapter1.StrictArrowFiber
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Algebra.Group.End

open CategoryTheory Opposite HigherToposTheory.StrictArrowFiber
open scoped Simplicial

namespace HigherToposTheory.StrictArrowFiberMoving

abbrev P := Equiv.Perm (Fin 3)
abbrev One := SingleObj P
abbrev pt : One := SingleObj.star P
private abbrev a : P := Equiv.swap 0 1
private abbrev b : P := Equiv.swap 1 2

-- A whole parameter type of varying noncommuting labels at any degree.
example (k : SimplexCategoryᵒᵖ) (u : P → P) (g : P) :
    classify (x := pt) (y := pt) ((includeHom pt pt).app k (u g)) rfl = u g := by
  apply includeHom_injective k
  exact includeHom_classify _ _

-- The pointwise pullback really recovers the chosen map of parameter types.
example (k : SimplexCategoryᵒᵖ) (u : P → P) (g : P) :
    let top : P ⟶ (nerve (Arrow One)).obj k :=
      ↾fun t ↦ (includeHom pt pt).app k (u t)
    let bottom : P ⟶ (constant PUnit).obj k := ↾fun _ ↦ PUnit.unit
    let pb := (isPullback pt pt).app k
    pb.lift top bottom rfl g = u g := by
  dsimp only
  apply includeHom_injective (x := pt) (y := pt) k
  let top : P ⟶ (nerve (Arrow One)).obj k := ↾fun t ↦ (includeHom pt pt).app k (u t)
  let bottom : P ⟶ (constant PUnit).obj k := ↾fun _ ↦ PUnit.unit
  exact ConcreteCategory.congr_hom (C := Type 0)
    (((isPullback pt pt).app k).lift_fst top bottom rfl) g

-- In degree two, actual loops distinguish the two orderings.
example :
    (includeHom pt pt).app (op ⦋2⦌) (b * a) ≠
      (includeHom pt pt).app (op ⦋2⦌) (a * b) := by
  intro h
  have h' := includeHom_injective (x := pt) (y := pt) (op ⦋2⦌) h
  exact (by decide : (b * a) (0 : Fin 3) ≠ (a * b) 0)
    (congrArg (fun g : P ↦ g 0) h')

end HigherToposTheory.StrictArrowFiberMoving
