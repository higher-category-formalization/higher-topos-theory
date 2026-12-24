module

import HigherToposTheory.Chapter7.DyadicGroupoidTower

/-!
# Explicit witnesses for the dyadic groupoid tower

Concrete checks accompanying `HigherToposTheory.Chapter7.DyadicGroupoidTower`
([HTT Example 7.1.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733), clause (1)):

1. On the one-object groupoid `Stage 0`, `double` multiplies morphisms by `2`.
2. For `N = 3`, the finite prefix coordinates `(2, 1, 0, 0)` satisfy the bonding equations between
   `trivialPoint` and `alternatingPoint`.
3. Lifting the arrow `5` out of `(bond 0).obj (zeroStage 1)` along `bond 0` produces a concrete
   object `extend (zeroStage 0) 5` whose image matches `5`.
4. `trivialPoint` and `alternatingPoint` give two distinct components in `SSet.π₀ (nerve Lim)` that
   map to the same element of the singleton `ComponentsLimit`.
5. `simplex_existsUnique` uniquely lifts compatible `0`-simplices in every stage to `nerve Lim`.
-/

open CategoryTheory HigherToposTheory.DyadicTower

namespace HigherToposTheory.Examples.DyadicGroupoidTower

/-- `double` acts on morphisms of `Stage 0` by multiplication by `2`. -/
example : val (double.map (arr 3 : zeroStage 0 ⟶ zeroStage 0)) = 6 := by
  rfl

/-- Concrete finite-prefix solution up to stage `3`: `(a₀, a₁, a₂, a₃) = (2, 1, 0, 0)`. -/
example :
    finitePrefixCoord 0 3 = 2 ∧
    finitePrefixCoord 1 2 = 1 ∧
    finitePrefixCoord 2 1 = 0 ∧
    finitePrefixCoord 3 0 = 0 := by
  decide

/-- The stage-`3` finite prefix satisfies each bonding equation `k = 0, 1, 2`. -/
example (k : ℕ) (hk : k < 3) :
    (bond k).map
        (arr (finitePrefixCoord (k + 1) (3 - (k + 1))) :
          (atStage (k + 1)).obj trivialPoint ⟶ (atStage (k + 1)).obj alternatingPoint) =
      arr (finitePrefixCoord k (3 - k)) :=
  finitePrefixCoord_bond 3 k hk

/-- Concrete isofibration lift at `n = 0` for the morphism `5` out of `(bond 0).obj (zeroStage 1)`. -/
example :
    let z : Stage 1 := extend (zeroStage 0) 5
    (bond 0).obj z = zeroStage 0 ∧
      val ((bond 0).map (arr 0 : zeroStage 1 ⟶ z)) = 5 := by
  refine ⟨pref_extend (zeroStage 0) 5, ?_⟩
  change (2 : ℤ) * 0 + (extend (zeroStage 0) 5).twist (Fin.last 0) - 0 = 5
  dsimp only [extend]
  rw [Fin.snoc_last]
  simp

/-- `trivialPoint` and `alternatingPoint` yield distinct components in `SSet.π₀ (nerve Lim)` with
the same image in the singleton `ComponentsLimit`. -/
example :
    let x := SSet.π₀.mk (X := nerve Lim) (nerveEquiv.symm trivialPoint)
    let y := SSet.π₀.mk (X := nerve Lim) (nerveEquiv.symm alternatingPoint)
    x ≠ y ∧ compare x = compare y := by
  refine ⟨?_, Subtype.ext (funext fun n ↦ (stage_connected n).elim _ _)⟩
  intro hxy
  exact not_hom.false ((nerve_component_iff trivialPoint alternatingPoint).mp hxy).some

open scoped Simplicial in
/-- The compatible `0`-simplices of `alternatingPoint` lift uniquely to `nerve Lim`. -/
example :
    ∃! q : (nerve Lim) _⦋0⦌,
      ∀ n, (nerveMap (atStage n)).app _ q = nerveEquiv.symm (alternatingPoint.obj n) := by
  refine simplex_existsUnique 0 (fun n ↦ nerveEquiv.symm (alternatingPoint.obj n)) fun n ↦ ?_
  apply ComposableArrows.ext₀
  rfl

end HigherToposTheory.Examples.DyadicGroupoidTower
