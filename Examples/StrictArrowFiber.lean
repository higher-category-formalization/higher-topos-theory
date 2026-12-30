module

public import HigherToposTheory.Chapter1.StrictArrowFiber
public import Mathlib.Algebra.Group.End

/-! # Fixed endpoints are a condition on whole simplices, not only on their vertices. -/
@[expose] public section

open CategoryTheory Opposite HigherToposTheory.StrictArrowFiber
open scoped Simplicial

namespace HigherToposTheory.StrictArrowFiberExamples

abbrev P := Equiv.Perm (Fin 3)
abbrev One := SingleObj P
abbrev pt : One := SingleObj.star P
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 1 2

/-- The actual fiber composition of the two loops is the noncommuting product in the right order. -/
theorem loops (k : SimplexCategoryᵒᵖ) :
    (composeFibers pt pt pt).app k ((strictFiberIso pt pt).hom.app k a, (strictFiberIso pt pt).hom.app k b) =
      (strictFiberIso pt pt).hom.app k (b*a) := composeFibers_on_points pt pt pt k a b

theorem not_reversed (k : SimplexCategoryᵒᵖ) :
    (composeFibers pt pt pt).app k ((strictFiberIso pt pt).hom.app k a, (strictFiberIso pt pt).hom.app k b) ≠
      (strictFiberIso pt pt).hom.app k (a*b) := by
  rw [loops]
  intro h
  have p := ((strictFiberIso pt pt).app k).toEquiv.injective h
  exact (by decide : (b*a) (0 : Fin 3) ≠ (a*b) 0) (congrArg (fun g : P ↦ g 0) p)

def moving : Arrow.mk (𝟙 pt) ⟶ Arrow.mk (X := pt) (Y := pt) (a : P) :=
  Arrow.homMk (𝟙 pt) (a : pt ⟶ pt) (by simp)
def movingEdge : (nerve (Arrow One)) _⦋1⦌ := ComposableArrows.mk₁ moving

/-- Every vertex in both base nerves is the unique object; this edge still fails the *strict*
endpoint condition because the right leg is nonidentity. -/
theorem moving_not_fixed : ¬ ∃ f : pt ⟶ pt, (includeHom pt pt).app (op ⦋1⦌) f = movingEdge := by
  rintro ⟨f, h⟩
  have h₀ := congrArg (fun H : ComposableArrows (Arrow One) 1 ↦ ((H.obj 0).hom : P)) h
  have h₁ := congrArg (fun H : ComposableArrows (Arrow One) 1 ↦ ((H.obj 1).hom : P)) h
  change (f : P) = (1 : P) at h₀
  change f = a at h₁
  exact (by decide : (1 : P) 0 ≠ a 0) (congrArg (fun g : P ↦ g 0) (h₀.symm.trans h₁))

/-- From the terminal to the initial vertex of the walking arrow, every degree of the fiber is empty. -/
theorem no_return (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((Limits.pullback endpoints (fixedPoint (1 : Fin 2) 0)).obj k) :=
  (no_arrows_iff_empty _ _ k).2 ⟨fun e ↦ (by decide : ¬(1 : Fin 2) ≤ 0) (leOfHom e)⟩

end HigherToposTheory.StrictArrowFiberExamples
