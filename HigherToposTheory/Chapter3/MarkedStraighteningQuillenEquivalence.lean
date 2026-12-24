module

public import HigherToposTheory.Chapter3.MarkedStraighteningArbitraryLabel
public import HigherToposTheory.Chapter3.MarkedStraighteningIdentityLabelEquivalence

/-!
# Marked straightening and unstraightening

[HTT Theorem 3.2.0.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=187)
uses the marked adjunction along the given coherent-realization label in
the contravariant enriched-diagram convention.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false in
/-- The original marked straightening and unstraightening are a Quillen
adjunction for any label and a Quillen equivalence for a simplicial
equivalence of labels. The model family uses the Cartesian slice and the
enriched projective classes over all bases and all target categories. -/
theorem exists_originalMarkedStraighteningQuillenEquivalence :
    ∃ (slice : ∀ S : SSet.{u}, ModelCategory (MarkedSSetOver S))
      (projective : ∀ B : SmallSimplicialCategory.{u}, ModelCategory (MarkedSimplicialPresheafDiagram B))
      (quillen : ∀ (S : SSet.{u}) (B : SmallSimplicialCategory.{u}) (φ : coherentRealization.obj S ⟶ B),
        letI := slice S; letI := projective B
        IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ)),
      (∀ S, @cofibrations (MarkedSSetOver S) _ (slice S).categoryWithCofibrations = cofibrationsOver S) ∧
      (∀ S, @weakEquivalences (MarkedSSetOver S) _ (slice S).categoryWithWeakEquivalences =
        cartesianEquivalences S) ∧
      (∀ S, @fibrations (MarkedSSetOver S) _ (slice S).categoryWithFibrations =
        (cofibrationsOver S ⊓ cartesianEquivalences S).rlp) ∧
      (∀ B, letI := projective B; cofibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveCofibrations B) ∧
      (∀ B, letI := projective B; weakEquivalences (MarkedSimplicialPresheafDiagram B) =
        projectiveWeakEquivalences B) ∧
      (∀ B, letI := projective B; fibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveFibrations B) ∧
      (∀ B, letI := projective B; trivialFibrations (MarkedSimplicialPresheafDiagram B) =
        projectiveTrivialFibrations B) ∧
      (∀ (S : SSet.{u}) (B : SmallSimplicialCategory.{u}) (φ : coherentRealization.obj S ⟶ B),
        SimplicialFunctor.IsGeometricEquivalence φ →
          letI := slice S; letI := projective B
          (quillen S B φ).leftDerived.IsEquivalence) := by
  obtain ⟨slice, projective, _, hSC, hSW, _, hPC, hPW, hPF, hPT, hIdentity⟩ :=
    exists_originalMarkedStraighteningIdentityLabelEquivalence.{u}
  let quillen (S : SSet.{u}) (B : SmallSimplicialCategory.{u}) (φ : coherentRealization.obj S ⟶ B) :
      letI := slice S; letI := projective B
      IsQuillenAdjunction (coherentMarkedStraighteningAdjunction φ) := by
    let := slice S
    let := projective B
    exact coherentMarkedStraightening_isQuillenAdjunction φ (hSC S) (hSW S) (hPC B) (hPF B)
  refine ⟨slice, projective, quillen, hSC, hSW, ?_, hPC, hPW, hPF, hPT, ?_⟩
  · intro S
    let := slice S
    let : CategoryWithCofibrations (MarkedSSetOver S) := (slice S).categoryWithCofibrations
    let : CategoryWithWeakEquivalences (MarkedSSetOver S) := (slice S).categoryWithWeakEquivalences
    let : CategoryWithFibrations (MarkedSSetOver S) := (slice S).categoryWithFibrations
    rw [← hSC S, ← hSW S]
    exact (trivialCofibrations_rlp (C := MarkedSSetOver S)).symm
  · intro S B φ hφ
    let := slice S
    let := projective (coherentRealization.obj S)
    let := projective B
    exact coherentMarkedStraightening_leftDerived_isEquivalence_of_geometricEquivalence φ
      (hSC S) (hSW S) (hPC _) (hPC B) (hPF _) (hPF B) (hPW _) (hPW B) (hIdentity S) hφ

end HigherToposTheory
