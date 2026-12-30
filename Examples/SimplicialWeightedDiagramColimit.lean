module

import HigherToposTheory.Chapter4.SimplicialWeightedDiagramColimit
import HigherToposTheory.Chapter4.DiscreteIndexEnrichedDiagrams
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
A single walking span has different representable-weighted colimits at
its apex and its left endpoint.
-/

open CategoryTheory Limits MonoidalClosed
open HigherToposTheory HigherToposTheory.EnrichedPresheafEmbedding
open HigherToposTheory.SimplicialWeightedDiagramColimit

namespace HigherToposTheory.Examples.SimplicialWeightedDiagramColimit

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj PUnit
private abbrev Two : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool

private def leg (b : Bool) : Point ⟶ Two where
  app _ := ↾fun _ ↦ b
  naturality _ _ _ := rfl

private abbrev diagram (b : Bool) := DiscreteIndex.enrich (span (leg b) (𝟙 Point))
private abbrev index := discreteSimplicialCategory (Cat.of WalkingSpan)

private abbrev weighted (b : Bool) (j : index) :=
  obj kanEnrichedTensors (diagram b) (representablePresheaf index j)

/-- Evaluating the two represented weights gives nonisomorphic simplicial
sets, witnessed already in degree zero. -/
theorem weightedValues_differ (b : Bool) : IsEmpty (weighted b .left ≅ weighted b .zero) := by
  refine ⟨fun e ↦ ?_⟩
  let k : Two ≅ Point :=
    (representableIso kanEnrichedTensors (diagram b) WalkingSpan.left).symm ≪≫ e ≪≫
      representableIso kanEnrichedTensors (diagram b) WalkingSpan.zero
  let d := Opposite.op (SimplexCategory.mk 0)
  have h : Mono (k.hom.app d) := (NatTrans.mono_iff_mono_app k.hom).1 inferInstance d
  have hi : Function.Injective (k.hom.app d) := (mono_iff_injective _).1 h
  have he : (false : Bool) = true := @hi false true (Subsingleton.elim (α := PUnit) _ _)
  contradiction

end

end HigherToposTheory.Examples.SimplicialWeightedDiagramColimit
