module

import HigherToposTheory

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

private abbrev middleHorn := (Λ[2, 1] : SSet.{u})
private abbrev middleVertex : (Δ[0] : SSet.{u}) ⟶ middleHorn :=
  SSet.const (innerHornTwoOneVertex 1)

-- A total equivalence over the middle horn gives the comparison at its middle vertex
-- and the Cartesian equivalence of the natural markings over the horn itself.
example {X Y : SSet.{u}} {p : X ⟶ middleHorn} {q : Y ⟶ middleHorn}
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (f : X ⟶ Y) (w : f ≫ q = p)
    (hf : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (he : SimplicialMap.IsCategoricalEquivalence f) :
    ¬ middleHorn.{u}.Quasicategory ∧
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w middleVertex) ∧
      MarkedSSet.IsCartesianEquivalence
        ((MarkedSSet.naturalOverHomEquiv hp hq).symm ⟨Over.homMk f w, hf⟩) := by
  have tests := cartesianFibrationEquivalence_tfae hp hq f w hf
  have fibers : ∀ s : (Δ[0] : SSet.{u}) ⟶ middleHorn,
      SimplicialMap.IsCategoricalEquivalence (baseChangeMap w s) := (tests.out 1 2).1 he
  exact ⟨not_quasicategory_horn_two_one, fibers middleVertex, (tests.out 1 3).1 he⟩
