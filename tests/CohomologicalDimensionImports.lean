module

import HigherToposTheory.Chapter7.CohomologicalDimension

/-!
Import regression test: the statements on cohomological dimension can be used after importing only
`HigherToposTheory.Chapter7.CohomologicalDimension`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint cylinderMappingFiber
  cylinderMappingFiberComponentsEquiv)
open scoped Simplicial

universe u

variable {X : SSet.{u + 1}} {t : X _⦋0⦌}

/-- Two points of the mapping space from the final object to a `2`-connective object lie in the same
component if the homotopy dimension is at most `1`. -/
example (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    (hn : HasHomotopyDimensionLE X t (1 : ℕ)) {x : X _⦋0⦌}
    (hx : IsNConnectiveObject ((2 : ℕ) : WithTop ℕ) x) (v w : (cylinderMappingFiber t x) _⦋0⦌) :
    π₀.mk v = π₀.mk w := by
  obtain ⟨h⟩ := hn.nonempty_unique_π₀_mappingSpace hX.connectivityAmbient ht hx
  exact Subsingleton.elim _ _

/-- Homotopy dimension at most `1` gives cohomological dimension at most `3`, and in degree `4` all
Eilenberg-MacLane objects are allowed. -/
example (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t)
    (hn : HasHomotopyDimensionLE X t (1 : ℕ))
    {p : ((MonoidalClosed.internalHom.obj (op (Δ[1] : SSet.{u + 1}))).obj X) _⦋0⦌}
    (hp : IsEilenbergMacLaneObject 4 p) : Subsingleton (HomotopyCategory.mk t ⟶
      HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p)) :=
  (hasCohomologicalDimensionLE_iff_of_one_le (n := 3) (by decide)).1
    ((hX.hasCohomologicalDimensionLE ht hn).mono (by decide)) 4 (by decide) p hp
