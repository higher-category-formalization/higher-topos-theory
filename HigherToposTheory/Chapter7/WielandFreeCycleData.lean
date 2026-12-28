module

public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
public import HigherToposTheory.Chapter7.WielandCycleProductData
public import HigherToposTheory.Chapter7.WielandCycleDetectBoundary

/-!
# Boundary columns for finite mod-two cycles

Each simplex gives a function on normalized cochains. Summing these functions
over the faces records the boundary without requiring a finite simplicial set.
-/

public section
noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FreeCycle

variable {X : SSet.{0}} {n : ℕ}

/-- Evaluation of a normalized cochain at a simplex. -/
@[expose] def coord (u : X _⦋n⦌) : NC X n → ZMod 2 :=
  fun d => d.val u

/-- The boundary column of a simplex, with repeated faces counted modulo two. -/
@[expose] def column (u : X _⦋n + 1⦌) : NC X n → ZMod 2 :=
  ∑ i : Fin (n + 2), coord (X.δ i u)

end HigherToposTheory.WielandTower.FreeCycle
