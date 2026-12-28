module

public import HigherToposTheory.Foundations.EilenbergMacLaneComparison

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoWitness

/-- A vertex and uniqueness in degrees zero and one give fillers through dimension two. -/
public theorem fills {X : SSet.{0}} (x : X _⦋0⦌)
    (hl : ∀ k, k < 2 → Subsingleton (X _⦋k⦌)) (n : ℕ) (hn : n ≤ 2)
    (a : (∂Δ[n] : SSet.{0}) ⟶ X) : ∃ b : Δ[n] ⟶ X, (boundary n).ι ≫ b = a :=
  ⟨SSet.const x, EilenbergMacLaneComparison.boundary_hom_eq (n := 0) hl hn _ _⟩

end HigherToposTheory.WielandTower.TwoWitness
