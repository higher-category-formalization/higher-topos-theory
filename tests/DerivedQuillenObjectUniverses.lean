module

import HigherToposTheory

open CategoryTheory HigherToposTheory HomotopicalAlgebra
open HigherToposTheory.SplitUniverseQuillen (BifibrantCategory)
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

example : List Lean.Name := [
  ``presentNerveIso_naturality, ``totalIso, ``projection_label,
  ``strictFiberIso, ``strictFiberIso_fst, ``strictFiberIso_snd,
  ``mate_transport, ``leftEdge_transport, ``rightEdge_transport,
  ``originalAdjunction, ``originalAdjunctionOnNerves,
  ``exists_originalCylinders, ``exists_originalDerivedTransitions]

-- The exact orientation rejected by the previous wrapper and its reverse.
example (C : Type 0) [EnrichedCategory SSet.{1} C] :
    nerve C = SimplicialNerve (ForgetEnrichment SSet.{1} C) := rfl

example (C : Type 1) [EnrichedCategory SSet.{0} C] :
    nerve C = SimplicialNerve (ForgetEnrichment SSet.{0} C) := rfl

-- The original source and target sizes need not agree, even before model structure.
example (C : Type 0) (D : Type 2) [EnrichedCategory SSet.{1} C] [EnrichedCategory SSet.{1} D]
    (F : EnrichedFunctor SSet.{1} C D) : Type 2 :=
  LeanFormalizations.Quasicategories.SimplicialEnrichedCollage F
