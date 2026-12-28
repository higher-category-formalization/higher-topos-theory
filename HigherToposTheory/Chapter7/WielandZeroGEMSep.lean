module

public import HigherToposTheory.Chapter7.WielandZeroGEMData

/-!
# Separation of vertices by degree-zero coordinates

For HTT Warning 7.2.2.31, each coordinate of a vertex is a cocycle on the
point, so its value on the unique endomorphism of ⦋0⦌ determines it.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM SeedCup

private theorem eval_injective (ι : Type) :
    Function.Injective (fun (x : (gem (deg0 ι)) _⦋0⦌) (i : ι) =>
      emEval (gemProjection (deg0 ι) i) x) := by
  intro x y h
  funext i
  apply Subtype.ext
  apply Subtype.ext
  funext α
  rw [Subsingleton.elim α (𝟙 _)]
  exact congrFun h i

/-- The vertices embed in the Boolean functions on the coordinate set. -/
theorem vertices_finite (ι : Type) [Finite ι] : Finite ((gem (deg0 ι)) _⦋0⦌) :=
  Finite.of_injective _ (eval_injective ι)

/-- Coordinate projections realize functions separating any two distinct vertices. -/
theorem real_sep (ι : Type) (x y : (gem (deg0 ι)) _⦋0⦌) (hne : x ≠ y) :
    ∃ f, Real ι f ∧ f x ≠ f y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ((eval_injective ι).ne hne)
  exact ⟨_, ⟨gemProjection (deg0 ι) i, rfl, Hull.seed (coord_cls _ i), rfl⟩, hi⟩

end HigherToposTheory.WielandTower.ZeroGEM
