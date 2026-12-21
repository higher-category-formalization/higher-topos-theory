module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PointPairs
public import HigherToposTheory.Chapter2.FullSubcategoryBoundarySections

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]

theorem leftBoundaryZero :
    HasLiftingProperty (SSet.boundary.{u} 0).ι (leftEndpoint C D) :=
  hasLiftingProperty_boundary_zero_of_surjective_vertices _ leftEndpoint_surj_vertices

theorem rightBoundaryZero :
    HasLiftingProperty (SSet.boundary.{u} 0).ι (rightEndpoint C D) :=
  hasLiftingProperty_boundary_zero_of_surjective_vertices _ rightEndpoint_surj_vertices

private theorem rlp_of_boundaries {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} n).ι f) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp f := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact h n

/-- Reduces the categorical equivalences of the proposed span to actual
positive-dimensional boundary lifts. -/
theorem span_of_positive_boundary_lifts
    (hl : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} (n+1)).ι (leftEndpoint C D))
    (hr : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{u} (n+1)).ι (rightEndpoint C D)) :
    SSet.categoricalEquivalences (leftEndpoint C D) ∧
      SSet.categoricalEquivalences (rightEndpoint C D) := by
  constructor <;> apply SSet.categoricalEquivalence_of_rlp_monomorphisms
  · exact rlp_of_boundaries _ (Nat.casesOn · leftBoundaryZero hl)
  · exact rlp_of_boundaries _ (Nat.casesOn · rightBoundaryZero hr)

end HigherToposTheory.AdjointFunctorCategories
