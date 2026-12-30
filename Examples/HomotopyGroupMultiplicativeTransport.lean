module

import HigherToposTheory.Chapter1.HomotopyGroupMultiplicativeTransport

/-! Move a class from the bottom of a cylinder to the top. Projection
onto the first factor detects exactly which powers were already trivial. -/

open HigherToposTheory
open scoped unitInterval Topology Topology.Homotopy

namespace HigherToposTheoryExamples.HomotopyGroupMultiplicativeTransport

variable {X : Type*} [TopologicalSpace X]

private def bottom : C(X, X × I) := (ContinuousMap.id X).prodMk (.const X 0)

private def vertical (x : X) : Path (bottom x) (x, (1 : I)) :=
  (Path.refl x).prod Path.id

example (x : X) (j m : ℕ) (a : π_ (j + 1) X x) :
    (homotopyGroupEquivOfPath (vertical x) (homotopyGroupMap bottom x j a)) ^ m = 1 ↔ a ^ m = 1 := by
  rw [homotopyGroupEquivOfPath_pow_eq_one_iff, ← map_pow]
  constructor
  · intro h
    have hp := congrArg (homotopyGroupMap (ContinuousMap.fst : C(X × I, X)) (bottom x) j) h
    rw [map_one] at hp
    change ((homotopyGroupMap ContinuousMap.fst (bottom x) j).comp (homotopyGroupMap bottom x j)) _ = _ at hp
    rw [← homotopyGroupMap_comp] at hp
    exact (homotopyGroupMap_id x j _).symm.trans hp
  · intro h
    rw [h, map_one]

end HigherToposTheoryExamples.HomotopyGroupMultiplicativeTransport
