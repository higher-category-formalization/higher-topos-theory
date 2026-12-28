module

public import HigherToposTheory.Chapter7.WielandGridBoundaryData

/-!
# Transport across equal shuffle degrees

Exchanging the factors changes the expression for the degree of a shuffle
and of each of its faces.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

variable {X Y : SSet.{0}} {p q : ℕ}

/-- A weight gives equal values on pullbacks along pointwise equal projections
after identifying the two source degrees. -/
theorem eval_cast {m n : ℕ} (e : m = n) (w : Weight X Y)
    (u : X _⦋p⦌) (v : Y _⦋q⦌)
    (a : ⦋m⦌ ⟶ ⦋p⦌) (b : ⦋m⦌ ⟶ ⦋q⦌) (c : ⦋n⦌ ⟶ ⦋p⦌) (d : ⦋n⦌ ⟶ ⦋q⦌)
    (ha : ∀ i, a.toOrderHom i = c.toOrderHom (Fin.cast (show m + 1 = n + 1 by omega) i))
    (hb : ∀ i, b.toOrderHom i = d.toOrderHom (Fin.cast (show m + 1 = n + 1 by omega) i)) :
    w m (X.map a.op u, Y.map b.op v) = w n (X.map c.op u, Y.map d.op v) := by
  subst n
  rw [SimplexCategory.Hom.ext a c (OrderHom.ext _ _ (funext ha)),
    SimplexCategory.Hom.ext b d (OrderHom.ext _ _ (funext hb))]

/-- Transporting vertex indices commutes with skipping the omitted vertex of a face. -/
theorem succ_cast {m n : ℕ} (e : m = n) (i : Fin (m + 2)) (j : Fin (m + 1)) :
    Fin.cast (show m + 2 = n + 2 by omega) (i.succAbove j) =
      (Fin.cast (show m + 2 = n + 2 by omega) i).succAbove (Fin.cast (by omega) j) := by
  subst n
  rfl

end HigherToposTheory.WielandTower.GridBoundary
