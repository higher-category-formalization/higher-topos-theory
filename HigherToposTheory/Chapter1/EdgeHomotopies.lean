module

public import Mathlib.AlgebraicTopology.Quasicategory.CompStruct

/-!
# Homotopy of edges with fixed endpoints

HTT Proposition 1.2.3.5 uses triangles whose edge between the two target
vertices is degenerate. These homotopies agree with the corresponding
homotopies in the truncation to dimension two.
-/

@[expose] public section

open scoped Simplicial

universe u

namespace HigherToposTheory

/-- A homotopy of parallel edges with the degenerate edge at their common target. -/
def TargetHomotopic {X : SSet.{u}} {x y : X _⦋0⦌} (f g : SSet.Edge x y) : Prop :=
  Nonempty (SSet.Edge.CompStruct f (SSet.Edge.id y) g)

/-- HTT Proposition 1.2.3.5. Target-side homotopy of parallel edges in an
arbitrary quasicategory is an equivalence relation. -/
theorem targetHomotopic_equivalence {X : SSet.{u}} [SSet.Quasicategory X]
    (x y : X _⦋0⦌) : Equivalence (TargetHomotopic (x := x) (y := y)) where
  refl f := SSet.Truncated.HomotopicL.refl (f := f)
  symm h := SSet.Truncated.HomotopicL.symm h
  trans h₁ h₂ := SSet.Truncated.HomotopicL.trans h₁ h₂

end HigherToposTheory
