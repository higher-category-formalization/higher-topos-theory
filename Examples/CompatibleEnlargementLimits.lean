module

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementLimits
import HigherToposTheory.Chapter3.EnrichedModel.TrivialExcellentModelCategory
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.Order.Fin.Basic

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Opposite
open HigherToposTheory HigherToposTheory.EnrichedModel HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.Examples.CompatibleEnlargementLimits

noncomputable section

attribute [local instance] enrichedCategory

local instance : ModelCategory (Type 0) := trivialModelStructure _
local instance : ModelCategory (Type 1) := trivialModelStructure _
local instance : (weakEquivalences (Type 0)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial _
local instance : (weakEquivalences (Type 1)).IsMonoidal :=
  weakEquivalences_isMonoidal_trivial _
local instance : (uliftFunctor.{1, 0}).Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts uliftFunctor.{1, 0}

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorLeft X) :=
  have := (isExcellentModelCategory_trivial (Type 0)).preservesColimits_tensorLeft X
  inferInstance

local instance (X : Type 0) : PreservesColimit (Functor.empty.{0} (Type 0)) (tensorRight X) :=
  have := (isExcellentModelCategory_trivial (Type 0)).preservesColimits_tensorRight X
  inferInstance

local instance (X : Type 1) : PreservesColimit (Functor.empty.{0} (Type 1)) (tensorLeft X) :=
  have := (isExcellentModelCategory_trivial (Type 1)).preservesColimits_tensorLeft X
  have := preservesColimitsOfSize_shrink.{0, 0, 1, 1} (tensorLeft X)
  inferInstance

local instance (X : Type 1) : PreservesColimit (Functor.empty.{0} (Type 1)) (tensorRight X) :=
  have := (isExcellentModelCategory_trivial (Type 1)).preservesColimits_tensorRight X
  have := preservesColimitsOfSize_shrink.{0, 0, 1, 1} (tensorRight X)
  inferInstance

private abbrev Old := EnrichedCat.{0, 1, 0} (Type 0)
private abbrev Enlarged := EnrichedCat.{1, 2, 1} (Type 1)
private abbrev L := changeBaseLift.{0, 1} uliftFunctor.{1, 0}
private abbrev oldModel := (isExcellentModelCategory_trivial (Type 0)).enrichedModel
private abbrev enlargedModel := (isExcellentModelCategory_trivial (Type 1)).enrichedModel

local instance : ModelCategory Old := oldModel
local instance : ModelCategory Enlarged := enlargedModel
local instance : IsLocallyPresentable.{0} Old :=
  (isExcellentModelCategory_trivial (Type 0)).isLocallyPresentable_enrichedCat
local instance : IsLocallyPresentable.{1} Enlarged :=
  (isExcellentModelCategory_trivial (Type 1)).isLocallyPresentable_enrichedCat
local instance : HasLimitsOfSize.{0, 0} Old := hasLimitsOfSize_of_isLocallyPresentable
local instance : HasLimitsOfSize.{1, 1} Enlarged := hasLimitsOfSize_of_isLocallyPresentable
local instance : HasLimitsOfSize.{0, 0} Enlarged := hasLimitsOfSizeShrink.{0, 0, 1, 1} _

private def stages : (Fin 2)ᵒᵖ ⥤ Fin 2 :=
  (orderDualEquivalence (Fin 2)).inverse ⋙ Fin.revOrderIso.monotone.functor

private def walkingComparison : (Fin 2)ᵒᵖ ⥤ Old :=
  stages ⋙ ComposableArrows.mk₁
    (selectObject (Type 0) (C := walkingIsomorphism (Type 0)) WalkingIsomorphismObject.source)

/-- The top-cone comparison acts on a diagram that moves from a point to
the walking isomorphism, whose object types have different cardinalities. -/
example
    (h : CompatibleModelEnlargement (isExcellentModelCategory_trivial (Type 0))
      (isExcellentModelCategory_trivial (Type 1)) uliftFunctor.{1, 0})
    (hc : IsHomotopyLimit (topCone walkingComparison)) :
    ¬ Nonempty ((walkingComparison.obj (op 1) : Type) ≃ (walkingComparison.obj (op 0) : Type)) ∧
      IsHomotopyLimit (topCone (walkingComparison ⋙ L)) := by
  refine ⟨?_, h.preservesHomotopyLimit_topCone_changeBaseLift walkingComparison hc⟩
  change ¬ Nonempty (PUnit.{1} ≃ WalkingIsomorphismObject.{0} (Type 0))
  rintro ⟨e⟩
  exact walkingIsomorphism_source_ne_target (Type 0)
    (e.symm.injective (Subsingleton.elim (α := PUnit.{1}) _ _))

end

end HigherToposTheory.Examples.CompatibleEnlargementLimits
