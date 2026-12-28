module

public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-!
# Pointed homotopy classes in the Wieland tower

A pointed transition map acts on classes by Mathlib's relative postcomposition.
This lets the stage induction use classes without choosing representatives.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{u}}

/-- Simplicial maps carrying the vertex `x` to `y`. -/
abbrev PMap (x : X _⦋0⦌) (y : Y _⦋0⦌) :=
  RelativeMorphism (.ofSimplex x) (.ofSimplex y)
    (SSet.const ⟨y, Subcomplex.mem_ofSimplex_obj y⟩)

/-- Classes of pointed maps under homotopy relative to the basepoint. -/
abbrev PClass (x : X _⦋0⦌) (y : Y _⦋0⦌) :=
  RelativeMorphism.HomotopyClass (.ofSimplex x) (.ofSimplex y)
    (SSet.const ⟨y, Subcomplex.mem_ofSimplex_obj y⟩)

variable {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}

/-- Postcompose pointed classes with a basepoint-preserving transition map. -/
def pushClass (q : Y ⟶ Z) (hq : q.app _ y = z) (c : PClass x y) : PClass x z :=
  c.postcomp (RelativeMorphism.ofSimplex₀ q y z hq) (by simp)

/-- On representatives, the transition acts by ordinary simplicial composition. -/
theorem pushClass_mk (q : Y ⟶ Z) (hq : q.app _ y = z) (f : PMap x y) :
    pushClass q hq f.homotopyClass =
      (RelativeMorphism.ofSimplex₀ (f.map ≫ q) x z (by
        have hf : f.map.app _ x = y := by
          simpa using f.map_eq_of_mem x (Subcomplex.mem_ofSimplex_obj x)
        exact (congrArg (q.app _) hf).trans hq)).homotopyClass := rfl

end HigherToposTheory.WielandTower
