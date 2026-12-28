module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# The six (2,2)-shuffles of two simplices

For the product test in HTT Warning 7.2.2.31, index the paths by
XXYY, XYXY, XYYX, YXXY, YXYX, YYXX. Each column records a vertex,
starting at the common origin and ending at (2,2).
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

/-- Number of X steps taken at each vertex. -/
@[expose] def L (i : Fin 6) : ⦋4⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom
    ⟨![![0, 1, 2, 2, 2], ![0, 1, 1, 2, 2], ![0, 1, 1, 1, 2],
       ![0, 0, 1, 2, 2], ![0, 0, 1, 1, 2], ![0, 0, 0, 1, 2]] i,
     by fin_cases i <;> decide⟩

/-- Number of Y steps taken at each vertex. -/
@[expose] def R (i : Fin 6) : ⦋4⦌ ⟶ ⦋2⦌ :=
  SimplexCategory.mkHom
    ⟨![![0, 0, 0, 1, 2], ![0, 0, 1, 1, 2], ![0, 0, 1, 2, 2],
       ![0, 1, 1, 1, 2], ![0, 1, 1, 2, 2], ![0, 1, 2, 2, 2]] i,
     by fin_cases i <;> decide⟩

/-- Exchanging X and Y reverses the order of the six paths. -/
theorem R_eq (i : Fin 6) : R i = L (Fin.rev i) := by
  fin_cases i <;> rfl

variable {X Y : SSet.{0}}

/-- Pull the two simplices back along the projections of the chosen path. -/
@[expose] def shuffle (u : X _⦋2⦌) (v : Y _⦋2⦌) (i : Fin 6) : (X ⊗ Y) _⦋4⦌ :=
  (X.map (L i).op u, Y.map (R i).op v)

end HigherToposTheory.WielandTower.SquareProbe
