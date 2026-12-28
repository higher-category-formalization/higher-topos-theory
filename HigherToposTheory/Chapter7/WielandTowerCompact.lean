module

public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Pointwise limits of simplicial maps

For the tower argument in Strom's Theorem 19, we take limits of sequences of
cylinder maps at each stage. Using the same ultrafilter at every stage lets us
combine finitely many coordinate equalities even across different targets.
-/

public section

universe u

open CategoryTheory Filter

namespace HigherToposTheory.WielandTower

/-- A sequence of maps into a degreewise finite simplicial set stabilizes at
each simplex along a fixed ultrafilter refining the tail filter. The resulting
values form a simplicial map, with no finiteness assumption on the source. -/
theorem exists_pointwise_limit {X Y : SSet.{u}} [∀ j, Finite (Y.obj j)]
    (f : ℕ → (X ⟶ Y)) :
    ∃ g : X ⟶ Y, ∀ j (x : X.obj j),
      ∀ᶠ n in (Ultrafilter.of Filter.atTop : Ultrafilter ℕ).toFilter,
        (f n).app j x = g.app j x := by
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have h (j) (x : X.obj j) : ∃ y : Y.obj j, ∀ᶠ n in U.toFilter, (f n).app j x = y :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun n => ⟨_, rfl⟩)
  choose g hg using h
  refine ⟨{ app := fun j => ↾(g j), naturality := ?_ }, hg⟩
  intro i j a
  ext x
  change g j (X.map a x) = Y.map a (g i x)
  obtain ⟨n, hi, hj⟩ := ((hg i x).and (hg j (X.map a x))).exists
  rw [← hi, ← hj]
  exact (f n).naturality_apply a x

end HigherToposTheory.WielandTower
