module

public import HigherToposTheory.Chapter7.WielandOpTensor
public import HigherToposTheory.Chapter7.WielandExchangeNorm
public import Mathlib.Algebra.Homology.BifunctorHomotopy

/-!
# Contraction to the first vertex of a standard simplex

The first vertex gives a contraction on each individual model. No
compatibility with maps changing the first vertex is presumed.
-/

@[expose] public section
open CategoryTheory SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp
noncomputable section

/-- Collapse onto the first vertex. -/
def collapse (m : SimplexCategory) : m ⟶ m := SimplexCategory.const m m 0

/-- A chain endomorphism supported in degree zero. -/
def Supported {A : Target} (f : A ⟶ A) : Prop :=
  ∀ n : ℕ, f.f (n+1) = 0

end
end HigherToposTheory.WielandTower.FourOp
