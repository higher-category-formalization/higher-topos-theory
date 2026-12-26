module

import HigherToposTheory.Chapter5.StandardSimplicialCover
import Mathlib.Algebra.Group.End

/-! A deck transformation changes the comparison label at the far end of a lifted edge. -/

open CategoryTheory Opposite HigherToposTheory HigherToposTheory.simplicialCover
open scoped Simplicial

private abbrev P := Equiv.Perm (Fin 3)
private def a : P := Equiv.swap 0 1
private def b : P := Equiv.swap 1 2

private def edge : (BG P) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star P) (X₁ := SingleObj.star P) a

private abbrev farFace : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 0

private def farLabel (g : P) : P :=
  let cover := simplicialCover (𝟙 (BG P))
  let moved := (mulLeft (𝟙 (BG P)) g).app (op ⦋1⦌) (edge, (1 : P))
  (((standardIsoNerveCodiscrete P).hom.app (op ⦋0⦌) (cover.map farFace.op moved)).obj 0).as

private theorem farLabel_eq (g : P) : farLabel g = g * a⁻¹ := by
  have h := ConcreteCategory.congr_hom ((standardIsoNerveCodiscrete P).hom.naturality farFace.op)
    ((mulLeft (𝟙 (BG P)) g).app (op ⦋1⦌) (edge, (1 : P)))
  have h' := congrArg (fun τ : nerve (Codiscrete P) _⦋0⦌ ↦ (τ.obj 0).as) h
  change farLabel g = (((standardIsoNerveCodiscrete P).hom.app (op ⦋1⦌)
    (edge, g * 1)).obj 1).as at h'
  rw [h', standardIsoNerveCodiscrete_obj]
  change (g * 1) * a⁻¹ = _
  rw [mul_one]

example : farLabel b = b * a⁻¹ ∧ farLabel b ≠ farLabel 1 := by
  rw [farLabel_eq b, farLabel_eq 1, one_mul]
  exact ⟨rfl, by decide⟩
