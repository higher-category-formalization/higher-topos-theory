module

import HigherToposTheory.Chapter3.MarkedStraighteningFiniteSkeletalAssembly
import all HigherToposTheory.Chapter3.MarkedStraighteningSkeletalBases
import all Examples.MarkedStraighteningSkeletalLocalCriteria

/-!
The actual successor from the vertex skeleton of the walking simplex
attaches its nondegenerate edge. Its endpoint satisfies the original local
criterion by the finite skeletal induction.
-/

section

open CategoryTheory HomotopicalAlgebra Limits SSet
open SSet.relativeCellComplexOfMono

universe u

namespace HigherToposTheory

open MarkedSimplicialPresheafDiagram

private theorem movingEdge_finiteSkeletalAssembly :
    (¬ IsIso (r edgeInitial.{u} 1)) ∧
      let T := ((edgeStages.{u}).obj 2).left
      ∃ (slice : ModelCategory (MarkedSSetOver T))
        (projective : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj T))),
        letI := slice; letI := projective
        ∃ q : IsQuillenAdjunction (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj T))),
          q.rightDerived.EssSurj ∧ q.WeakEquivalenceCriterion := by
  obtain ⟨slice, projective, quillen, _, _, _, _, _, _, _, hStages, _⟩ :=
    exists_originalMarkedStraighteningSkeletalCriteria.{u}
  let T := ((edgeStages.{u}).obj 2).left
  let := slice T
  let := projective (coherentRealization.obj T)
  let q := quillen T
  have hT : q.WeakEquivalenceCriterion := hStages edgeBase.{u} 2
  have : q.rightDerived.IsEquivalence := q.right_isEquivalence_iff_criterion.2 hT
  exact ⟨edgeTransition_not_iso, slice T, projective _, q, inferInstance, hT⟩

end HigherToposTheory
