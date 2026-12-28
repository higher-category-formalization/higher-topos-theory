module

public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Four triangle values of a tetrahedron

These coordinates on the degree-two Eilenberg–MacLane space detect
the first suspension kernel above the generator in HTT Warning 7.2.2.31.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

/-- Values of a normalized two-cocycle on the four faces, in deletion order. -/
def tetraBits (x : (EM 2) _⦋3⦌) : Fin 4 → ZMod 2 :=
  fun i => x.1.1 (SimplexCategory.δ i)

/-- The tetrahedron opposite a vertex of a four-simplex. -/
def tetraFace (y : (EM 2) _⦋4⦌) (i : Fin 5) : (EM 2) _⦋3⦌ :=
  (EM 2).map (SimplexCategory.δ i).op y

end HigherToposTheory.WielandTower
