module

import HigherToposTheory

/-! The Book root exposes the original relative nerve and its comparisons. -/

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen

example : List Lean.Name := [
  ``simplicialNerveEnrichmentULiftIso_naturality,
  ``DerivedQuillenAdjunction.ReplacementMaps.exists_derivedTransitionCylinders,
  ``EnrichedAdjunction.ofHomIso,
  ``counitMate_lift,
  ``HomAxioms.ofModelCompatible,
  ``originalAdjunctionOfSimplicialModels,
  ``originalAdjunction_of_simplicialModels,
  ``originalProjection,
  ``totalIso_over,
  ``originalSourceFiberIso,
  ``originalTargetFiberIso,
  ``originalCorrespondence_sourceInclusion,
  ``originalCorrespondence_targetInclusion,
  ``originalAdjunction,
  ``originalLeftEdge_transport,
  ``originalRightEdge_transport,
  ``exists_originalCylinders,
  ``exists_originalDerivedTransitions,
  ``exists_originalLeftReplacementMap,
  ``exists_originalRightReplacementMap]

open CategoryTheory EnrichedCategory HomotopicalAlgebra

universe u v

section

variable {C D : Type (max u v)} [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    [ModelCategory (ForgetEnrichment SSet.{u} C)] [ModelCategory (ForgetEnrichment SSet.{u} D)]
    {F : EnrichedFunctor SSet.{u} C D} {G : EnrichedFunctor SSet.{u} D C}

example (x : BifibrantCategory C) (y : BifibrantCategory D) :
    ((originalSourceInclusion F).obj x ⟶[SSet.{u}] (originalTargetInclusion F).obj y) =
      (F.obj x.val ⟶[SSet.{u}] y.val) := rfl

example {a : F.forget ⊣ G.forget} (q : IsQuillenAdjunction a) (A : EnrichedAdjunction F G)
    (hC : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} C))
    (hD : IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} D)) :
    (originalAdjunctionOfSimplicialModels q A hC hD).toIntervalCorrespondence =
      originalCorrespondence F := rfl

end
