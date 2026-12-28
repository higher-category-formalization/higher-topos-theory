module

public import HigherToposTheory.Chapter7.WielandDoubleLoopMap
public import HigherToposTheory.Chapter7.WielandDoubleTest

/-!
# Evaluating double inputs through product maps

For HTT Warning 7.2.2.31, curry the second interval of the test input.
The same family then tests every coordinate of the outgoing map.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

variable {ι κ : Type} (d : ι → ℕ) (t : ℕ) (a : DoubleTuple d t)

/-- The double input is the evaluation of a family fixed on the first loop's sides. -/
theorem exists_doubleInput_family :
    ∃ u : B2 ⊗ Δ[1] ⟶ loopFiber (gemPoint (fun i => d i - t)),
      (loopSides b2).ι ≫ u = SSet.const (loopPoint (gemPoint (fun i => d i - t))) ∧
      u ▷ Δ[1] ≫ loopEval (gemPoint (fun i => d i - t)) = doubleInput d t a :=
  exists_doubleLoopMap _ _ (doubleInput_sides d t a)

/-- Evaluate the family before reading a coordinate of the outgoing product map. -/
theorem doubleInput_family_eval
    {u : B2 ⊗ Δ[1] ⟶ loopFiber (gemPoint (fun i => d i - t))}
    (hu : u ▷ Δ[1] ≫ loopEval (gemPoint (fun i => d i - t)) = doubleInput d t a)
    {e : κ → ℕ} (g : gem (fun i => d i - t) ⟶ gem e) (j : κ) :
    u ▷ Δ[1] ≫ loopEval (gemPoint (fun i => d i - t)) ≫ g ≫ gemProjection e j =
      doubleInput d t a ≫ g ≫ gemProjection e j := by
  rw [← Category.assoc, hu]

end HigherToposTheory.WielandTower
