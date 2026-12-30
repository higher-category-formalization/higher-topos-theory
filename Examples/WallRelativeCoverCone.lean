module

import HigherToposTheory.Chapter5.WallRelativeCoverCone
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# The normalized covering-chain cone of an edge in a triangle

The coface sends the two vertices of the edge to different vertices of the triangle.
The triangle itself supplies the bounded model of the normalized target chains over
the group ring of the infinite cyclic group.
-/

open CategoryTheory HomologicalComplex Opposite Simplicial SSet

namespace HigherToposTheory.Examples.WallRelativeCoverCone

noncomputable section

private abbrev G := Multiplicative ℤ

private def α : (Δ[2] : SSet.{0}) ⟶ BG G :=
  SSet.const (ComposableArrows.mk₀ (SingleObj.star G))

private def face : (Δ[1] : SSet.{0}) ⟶ Δ[2] := stdSimplex.δ (2 : Fin 3)

private def faceVertexLabel (i : Fin 2) : Fin 3 :=
  stdSimplex.obj₀Equiv
    ((simplicialCover.map face α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i, 1)).1

example : faceVertexLabel 0 = 0 ∧ faceVertexLabel 1 = 1 ∧
    Module.Finite (MonoidAlgebra ℤ G)
      ((homotopyCofiber (coverNormalizedChainComplexMap face α)).homology 0) := by
  refine ⟨rfl, rfl, ?_⟩
  exact coverNormalizedChainComplexMap_cone_homology_finite face α
    (HomotopyEquiv.refl (coverNormalizedChainComplex α)) 3
    (coverNormalizedChainComplex_moduleFinite α) (coverNormalizedChainComplex_moduleProjective α)
    (coverNormalizedChainComplex_subsingleton_of_hasDimensionLT α 3) 0
    (fun i hi ↦ (Nat.not_lt_zero i hi).elim)

end

end HigherToposTheory.Examples.WallRelativeCoverCone
