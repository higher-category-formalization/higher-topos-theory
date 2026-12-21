module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.TwistedAttachmentLeftConsumer

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory SSet

namespace HigherToposTheory.AdjointFunctorCategories.TwistedAttachment

universe u

/-- The actual two endpoint maps fill against every specified monomorphism. -/
theorem endpointFibrations {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (leftEndpoint C D) ∧
      (MorphismProperty.monomorphisms SSet.{u}).rlp (rightEndpoint C D) :=
  endpointFibrations_of_higher_family_boundary_lifts
    (fun n ↦ leftFamilyBoundary_all (n+1))
    (fun n ↦ rightFamilyBoundary_all (n+1))

/-- A comparison retaining a prescribed paired lift along the original
monomorphism. -/
theorem relativeComparison {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {A : SSet.{u}} (i : A ⟶ (FunLeft C D : SSet)) [Mono i]
    (a : A ⟶ Paired C D) (ha : a ≫ leftEndpoint C D = i) :
    ∃ s : (FunLeft C D : SSet) ⟶ Paired C D,
      s ≫ leftEndpoint C D = 𝟙 _ ∧ i ≫ s = a ∧
      SSet.categoricalEquivalences (s ≫ rightEndpoint C D) :=
  relativeComparison_of_higher_family_boundary_lifts
    (fun n ↦ leftFamilyBoundary_all (n+1))
    (fun n ↦ rightFamilyBoundary_all (n+1)) i a ha


end HigherToposTheory.AdjointFunctorCategories.TwistedAttachment
