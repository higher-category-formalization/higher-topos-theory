module

public import HigherToposTheory.Chapter7.WielandDoubleCoefficient
public import HigherToposTheory.Chapter7.WielandDoubleLoopMap
public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandPositiveTuple

/-!
# Double loops in Wieland's cocycle products

For the first mapping fiber in HTT Warning 7.2.2.31, assemble the coordinates
before currying so that one map realizes all of them on the nose.
-/

public section

open CategoryTheory MonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

/-- Realize a twice-shifted tuple by a loop fixed on both ends and the basepoint path. -/
theorem exists_doubleLoopProduct {ι : Type} (d : ι → ℕ)
    (a : PositiveTuple (fun i => d i - 1 - 1)) :
    ∃ u : B2 ⊗ Δ[1] ⟶ loopFiber (gemPoint d),
      (loopSides b2).ι ≫ u = SSet.const (loopPoint (gemPoint d)) ∧
      ∀ i, u ▷ Δ[1] ≫ loopEval (gemPoint d) ≫ gemProjection d i =
        doubleLoopCoordinate (d i) (a i) := by
  let H := gemLift d (fun i => doubleLoopCoordinate (d i) (a i))
  have h : (relativeSides (loopSides b2)).ι ≫ H = SSet.const (gemPoint d) := by
    apply (gemHomEquiv d _).injective
    funext i
    exact doubleLoopCoordinate_sides (d i) (a i)
  obtain ⟨u, hu, he⟩ := exists_doubleLoopMap (gemPoint d) H h
  refine ⟨u, hu, fun i => ?_⟩
  rw [← Category.assoc, he]
  exact gemLift_projection d _ i

end HigherToposTheory.WielandTower
