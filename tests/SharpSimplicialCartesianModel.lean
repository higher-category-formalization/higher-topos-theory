module

import HigherToposTheory.Chapter3.SharpSimplicialCartesianModel

open CategoryTheory HigherToposTheory HigherToposTheory.MarkedSSet
open scoped MonoidalCategory

universe u

example : List Lean.Name :=
  [``sharpSliceEnrichment, ``sharpMapOverUnitEquiv, ``sharpMapOverEquiv_comp_families,
    ``sharpMapOverUnitEquiv_id, ``sharpMapOverUnitEquiv_comp,
    ``sharpSliceEnrichment_whiskerLeft, ``sharpSliceEnrichment_whiskerRight,
    ``sharpTensorMappingIso_uncurry, ``sharpCotensorMappingIso_uncurry,
    ``sharpTensorMappingIso_naturality, ``sharpCotensorMappingIso_naturality,
    ``sharpTensorParameterAdjunction, ``sharpTensorCotensorAdjunction,
    ``sharpTensor_preservesColimits_parameter, ``sharpTensor_preservesColimits_slice,
    ``exists_sharpSimplicialCartesianModelCategory]

example {S : SSet.{u}} (X Y Z : MarkedSSetOver S) :
    (eComp SSet.{u} X Y Z :
      (sharpMapOver X Y : SSet.{u}) ⊗ (sharpMapOver Y Z : SSet.{u}) ⟶
        (sharpMapOver X Z : SSet.{u})) = sharpMapOverComp X Y Z := rfl
