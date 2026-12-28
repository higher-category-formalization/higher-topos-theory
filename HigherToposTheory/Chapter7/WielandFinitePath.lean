module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd
import HigherToposTheory.Chapter7.WielandFiniteHom

/-!
# Simplicial paths in the Wieland tower

The mapping path fiber construction for HTT Warning 7.2.2.31 uses the
internal hom from the simplicial interval.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

namespace HigherToposTheory.WielandTower

/-- The simplicial path space of a stage of the tower. -/
noncomputable abbrev paths (Y : SSet.{0}) : SSet.{0} := (ihom Δ[1]).obj Y

/-- Each simplex of the path space is a map from a finite prism, so the
target need only be finite in each degree. -/
theorem finite_paths (Y : SSet.{0}) (hY : ∀ k, Finite (Y.obj k)) (k : SimplexCategoryᵒᵖ) :
    Finite ((paths Y).obj k) := by
  let K := SSet.stdSimplex.obj k.unop
  have := finite_hom (Δ[1] ⊗ K) Y hY
  exact Finite.of_equiv (Δ[1] ⊗ K ⟶ Y)
    (((ihom.adjunction Δ[1]).homEquiv K Y).trans SSet.yonedaEquiv)

end HigherToposTheory.WielandTower
