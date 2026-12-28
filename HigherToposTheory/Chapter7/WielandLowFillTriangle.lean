module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces

/-!
# Triangles for integrating a one-cocycle

For HTT Warning 7.2.2.31, the two edges from a chosen vertex to the endpoints
of an arbitrary edge form a boundary. A filler lets us apply the cocycle
identity to these three edges.
-/

public section

open CategoryTheory SSet Simplicial
open LeanFormalizations.Quasicategories.PrescribedTriangle

namespace HigherToposTheory.WielandTower.LowFill

/-- Extension across the two-simplex fills any three edges with matching endpoints. -/
theorem triangle (X : SSet.{0})
    (h : ∀ a : (∂Δ[2] : SSet.{0}) ⟶ X, ∃ b : Δ[2] ⟶ X, (boundary 2).ι ≫ b = a)
    (a b c : X _⦋1⦌) (hs : X.δ 1 a = X.δ 1 b) (ht : X.δ 0 a = X.δ 1 c)
    (he : X.δ 0 b = X.δ 0 c) :
    ∃ t : X _⦋2⦌, X.δ 2 t = a ∧ X.δ 1 t = b ∧ X.δ 0 t = c := by
  let e₀₁ := Edge.mk' a
  let e₁₂ := Edge.mk c ht.symm rfl
  let e₀₂ := Edge.mk b hs.symm he
  obtain ⟨t, ht⟩ := h (rim e₀₁ e₁₂ e₀₂)
  obtain ⟨ha, hc, hb⟩ := (restrict_iff e₀₁ e₁₂ e₀₂ t).mp ht
  exact ⟨yonedaEquiv t, ha, hb, hc⟩

end HigherToposTheory.WielandTower.LowFill
