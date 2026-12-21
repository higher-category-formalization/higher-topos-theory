module

import HigherToposTheory.Chapter6.GroupoidResolutionMappings

open CategoryTheory SSet HigherToposTheory HigherToposTheory.GroupoidResolution
open scoped Simplicial

universe u

example {C : SSet.{u}} [C.Quasicategory] (hC : HasSimplicialRealizations C)
    (f : (Δ[1] : SSet.{u}) ⟶ augmentedSimplicialObjectCategory C)
    (hf : ExhibitsGroupoidResolution f)
    (W : AugmentedSimplicialObjectIn C) (hW : IsGroupoidObject W.forget) :
    IsIso (precomposition f (functionSpaceVertexEquiv augmentedSimplicialObjectIndex C W)) :=
  hf.isIso_precomposition hC W hW
