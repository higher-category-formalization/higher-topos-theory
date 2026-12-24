module

public import HigherToposTheory.Chapter3.MarkedStraighteningIdentityLabelEquivalence

open CategoryTheory HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

/-- The ordinary public import gives the original derived equivalence
over the walking edge, using the actual model classes supplied by the
identity-label theorem. -/
example :
    ∃ (slice : ModelCategory (MarkedSSetOver (Δ[1] : SSet.{u})))
      (projective : ModelCategory (MarkedSimplicialPresheafDiagram (coherentRealization.obj (Δ[1] : SSet.{u})))),
      letI := slice; letI := projective
      ∃ q : IsQuillenAdjunction
        (coherentMarkedStraighteningAdjunction (𝟙 (coherentRealization.obj (Δ[1] : SSet.{u})))),
        q.leftDerived.IsEquivalence := by
  obtain ⟨slice, projective, q, _, _, _, _, _, _, _, h⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{u}
  exact ⟨slice _, projective _, q _, ((q _).left_isEquivalence_iff_criterion).2 (h _)⟩

end HigherToposTheory
