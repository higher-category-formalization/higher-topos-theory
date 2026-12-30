module
public import HigherToposTheory.Chapter1.HomogeneousBarCover
public import Mathlib.Algebra.Group.End

/-! # A nonabelian triangle and a non-initial marked vertex in the bar cover -/
@[expose] public section

open CategoryTheory HigherToposTheory.HomogeneousBar
open scoped Simplicial
namespace HigherToposTheory.HomogeneousBarExamples

abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 1 2

def triangle (i : Fin 3) : P := if i = 0 then 1 else if i = 1 then a⁻¹ else (b * a)⁻¹

theorem triangle_first : (simplex triangle).map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)) = a := by
  rw [simplex_map]
  simp [triangle]

theorem triangle_second : (simplex triangle).map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)) = b := by
  rw [simplex_map]
  simp [triangle]

theorem triangle_long : (simplex triangle).map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) = b*a := by
  rw [simplex_map]
  simp [triangle]

theorem triangle_not_reversed :
    (simplex triangle).map (homOfLE (show (0 : Fin 3) ≤ 2 by decide)) ≠ a*b := by
  rw [triangle_long]
  intro h
  have he := congrArg (fun p : P => p 0) h
  have hn : (b * a) (0 : Fin 3) ≠ (a * b) 0 := by decide
  exact hn he

theorem lift_middle :
    liftAt (simplex triangle) 1 (triangle 1) = triangle := liftAt_simplex ..

end HigherToposTheory.HomogeneousBarExamples
