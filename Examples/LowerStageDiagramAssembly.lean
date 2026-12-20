module

import HigherToposTheory.Chapter1.LowerStageDiagramAssembly
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Equiv.Bool

/-! Three lower stages with a change of Boolean coordinates at the middle stage. -/

open CategoryTheory HigherToposTheory

namespace LowerStageDiagramAssemblyExample

private abbrev stage (i : Fin 3) : Set (Fin 3) := Set.Iic i

private def coordinates (i : Fin 3) : Bool ≅ Bool :=
  if i = 1 then Equiv.boolNot.toIso else Iso.refl Bool

private def stages : LowerStageDiagram stage (Type) where
  monotone := fun _ _ hij _ hai ↦ hai.trans hij
  isLower i := IsLowerSet.Iic i
  cover a := ⟨a, show a ≤ a from le_rfl⟩
  diagram i := (Functor.const (stage i)).obj Bool
  transition {i j} _ := NatIso.ofComponents (fun _ ↦ coordinates i ≪≫ (coordinates j).symm)
    (by intros; simp)
  transition_comp _ _ _ := by simp

private theorem first_eq (a : Fin 3) : stages.first a = a :=
  le_antisymm (stages.first_le (show a ≤ a from le_rfl)) (stages.mem_first a)

/-- The map from vertex zero to vertex one flips the coordinate of the actual input. -/
example :
    (show Bool ⟶ Bool from stages.assemble.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)))
      false = true := by
  change ((coordinates (stages.first 0) ≪≫ (coordinates (stages.first 1)).symm).hom) false = true
  rw [first_eq, first_eq]
  rfl

/-- The composite across all three stages restores the original coordinate. -/
example :
    (show Bool ⟶ Bool from stages.assemble.map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)))
      false = false := by
  change ((coordinates (stages.first 0) ≪≫ (coordinates (stages.first 2)).symm).hom) false = false
  rw [first_eq, first_eq]
  rfl

/-- Restriction to the middle stage uses the change of coordinates at vertex zero. -/
example :
    (show Bool ⟶ Bool from (stages.restrictIso (1 : Fin 3)).hom.app
      ⟨0, show (0 : Fin 3) ≤ 1 by decide⟩) false = true := by
  change ((coordinates (stages.first 0) ≪≫ (coordinates 1).symm).hom) false = true
  rw [first_eq]
  rfl

end LowerStageDiagramAssemblyExample
