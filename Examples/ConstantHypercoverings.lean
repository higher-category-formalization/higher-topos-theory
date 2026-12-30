module

import HigherToposTheory.Chapter6.ConstantHypercoverings
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.SheafTopos

/-! HTT Lemma 6.5.3.5 in the ∞-topos of spaces and in sheaves of spaces on a topological space.
The finite matching shapes are nonempty from degree `1` on (in degree `n` they model the boundary
of the `n`-simplex), so the matching objects are genuine finite limits of copies of `U`. -/

open CategoryTheory TopologicalSpace HigherToposTheory Hypercovering SimplicialCoskeleton
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.ConstantHypercoverings

/-- Spaces: the constant simplicial object at a final space is a hypercovering. -/
example : ∃ t : spaces.{u} _⦋0⦌, IsHypercovering (SSet.const t : SimplicialObjectIn spaces.{u}) := by
  obtain ⟨t, ht⟩ := exists_isFinal_spaces.{u}
  exact ⟨t, isInfinityTopos_spaces.isHypercovering_const (isNConnectiveObject_of_isFinal ht ⊤)⟩

/-- Sheaves of spaces on a topological space: every `∞`-connective sheaf gives a constant
hypercovering, whether or not it is final. -/
example (X : Type (u + 1)) [TopologicalSpace X] [Small.{u} X]
    (U : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (hU : IsNConnectiveObject ⊤ U) :
    IsHypercovering
      (SSet.const U : SimplicialObjectIn (sheavesOfSpace X spaces.{u} : SSet.{u + 1})) :=
  (isInfinityTopos_sheavesOfSpace X).isHypercovering_const hU

/-- The finite matching shapes: in every degree some finite simplicial set is weakly equivalent
to the outgoing comma shape of the coskeleton. -/
example (n : ℕ) : ∃ (K : SSet.{u}) (_ : K.Finite) (g : K ⟶
    PointwiseKanExtension.rightCommaLink (diagramDegreeAtMost.{u} (coskeletonPrevDegree n))
      (CechTruncation.degreeVertex.{u} n)), simplicialGeometricWeakEquivalences g :=
  exists_finite_weakEquivalence_rightCommaLink _ n

end HigherToposTheoryExamples.ConstantHypercoverings
