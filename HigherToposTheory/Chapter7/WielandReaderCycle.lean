module

public import HigherToposTheory.Chapter7.WielandReaderRead
public import HigherToposTheory.Chapter7.WielandReaderPair

/-!
# Exchange of expanded rows on normalized cycles

For four copies of one cochain, the degree constraint identifies the weighted
cut evaluation on each simplex with the expanded row. For a cocycle, summing
over a normalized cycle then allows the two shuffle indices to be exchanged.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Exchange ShuffleWeight.Sum

variable {p q n b : ℕ} {m : SimplexCategory} {B : Nested complex}

/-- Expand the weighted cut evaluation of four identical cochains on one simplex. -/
theorem OnCuts.rowValue_eq (hB : OnCuts B) (u : (K.obj m).X n ⟶ Exchange.R)
    (h : p+q+b+2 = 3*n) (β : ⦋n+b+2⦌ ⟶ m) :
    rowValue u β p q = FourFace.fullRow h (fun l => u (leaf l)) β :=
  (hB.identical_cells (inDegree (X := K.obj m) u) β p q).symm.trans
    (hB.fullRow u h β)

/-- Exchanging the two shuffle indices preserves the sum of the expanded rows
of a cocycle over a finite normalized cycle. -/
theorem OnCuts.fullRows_cycle (hB : OnCuts B) (hf : Faces B)
    (u : (K.obj m).X n ⟶ Exchange.R) (hu : (K.obj m).d (n+1) n ≫ u = 0)
    (h : p+q+b+2 = 3*n)
    {J : Type} (s : Finset J) (β : J → (⦋n+b+2⦌ ⟶ m))
    (hx : (K.obj m).d (n+b+2) (n+b+2-1) (∑ j ∈ s, leaf (β j)) = 0) :
    (∑ j ∈ s, FourFace.fullRow h (fun l => u (leaf l)) (β j)) =
      ∑ j ∈ s, FourFace.fullRow (j := q) (l := p) (b := b) (by omega)
        (fun l => u (leaf l)) (β j) := by
  simpa only [hB.rowValue_eq u h, hB.rowValue_eq u (p := q) (q := p) (b := b) (by omega)]
    using hB.fixedRows hf p q u hu s β hx

end HigherToposTheory.WielandTower.FourOp.Specialize
