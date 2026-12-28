module

public import HigherToposTheory.Chapter7.WielandGridBoundaryData
public import HigherToposTheory.Chapter7.WielandGridCyclePaired

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPartition

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Changing the corner preserves the weighted face obtained by deleting it. -/
theorem paired_term (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q + 1⦌) (t : Flag p (q + 1)) :
    term (p := p) (q := q) w u v (changeCorner t) = term (p := p) (q := q) w u v t :=
  congrArg (w (p + q)) (GridCycle.paired (p := p) (q := q + 1) u v t.1 t.2 (p + q)
    (SimplexCategory.δ t.2) (Fin.succAbove_ne t.2))

end HigherToposTheory.WielandTower.GridBoundary
