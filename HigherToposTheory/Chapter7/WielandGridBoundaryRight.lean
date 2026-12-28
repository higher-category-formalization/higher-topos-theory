module

public import HigherToposTheory.Chapter7.WielandGridBoundaryData

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridBoundary

open GridPath GridPartition

variable {X Y : SSet.{0}} {p q : ℕ}

open scoped Classical in
/-- Summing the faces with a unique right coordinate gives the shuffles
of each face of the right simplex. -/
theorem right_sum (w : Weight X Y) (u : X _⦋p⦌) (v : Y _⦋q + 1⦌) :
    (∑ t : {t : Flag p (q + 1) // LoneR t}, term (p := p) (q := q) w u v t.val) =
      ∑ k : Fin (q + 2), ∑ b : Grid p q, read (p := p) (q := q) w u (Y.δ k v) b := by
  obtain ⟨e, he⟩ := GridFaces.reindex p q
  rw [← Fintype.sum_prod_type_right' (fun (b : Grid p q) (k : Fin (q + 2)) =>
    read (p := p) (q := q) w u (Y.δ k v) b)]
  exact Fintype.sum_equiv e _ _ fun t =>
    congrArg (w (p + q)) (GridFaces.face u v (he t))

end HigherToposTheory.WielandTower.GridBoundary
