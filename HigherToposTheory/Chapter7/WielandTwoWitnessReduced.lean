module

public import HigherToposTheory.Chapter7.WielandTwoWitnessData

/-!
# Vertices and edges of the two-simplex witness

Both factors of the ambient product have unique simplices below degree two.
Consequently every face of a generating triangle is the constant edge.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoWitness

open SimplicialEilenbergMacLane

/-- The subcomplex has at most one vertex and at most one edge. -/
theorem low (u : (EM 2) _⦋2⦌) (n : ℕ) (hn : n < 2) :
    Subsingleton ((K u) _⦋n⦌) := by
  have h : Subsingleton ((EM 2) _⦋n⦌) := subsingleton_cocycles_obj hn
  exact ⟨fun x y ↦ Subtype.ext (Prod.ext (h.elim _ _) (h.elim _ _))⟩

/-- Every triangle in the subcomplex has all three faces constant at the basepoint. -/
theorem spherical (u : (EM 2) _⦋2⦌) (v : (K u) _⦋2⦌) :
    ∀ i : Fin 3, (K u).δ i v = (SSet.const (X := K u) (z u)).app _ ((K u).δ i v) :=
  fun _ ↦ (low u 1 (by decide)).elim _ _

end HigherToposTheory.WielandTower.TwoWitness
