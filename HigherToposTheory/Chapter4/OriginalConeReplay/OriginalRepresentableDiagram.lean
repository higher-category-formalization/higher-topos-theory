module

import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O opHom)
open HigherToposTheory.SimplicialPresheaf (nativeYoneda)
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

universe u

local instance (priority := 2000) coneKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) coneKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}

local notation "B" => EnrichedCat.of SSet C
local notation "J" => EnrichedCat.of SSet I
local notation "Psh" => StrictEnrichedCocone.Presheaves (O B)
local notation "Diagrams" => EnrichedFunctorCategory SSet Iᵒᵖ Psh

/-- The original opposite diagram of covariant representables. -/
abbrev covariantRepresentableDiagram : Diagrams :=
  of ((opHom (C := J) (D := B) F).comp SSet.{u} (nativeYoneda (O B)))

/-- The literal constant diagram on the supplied presheaf. -/
abbrev presheafDiagonal (P : Psh) : Diagrams := of (constant SSet.{u} Iᵒᵖ P)

end

end HigherToposTheory.StrictEnrichedCocone
