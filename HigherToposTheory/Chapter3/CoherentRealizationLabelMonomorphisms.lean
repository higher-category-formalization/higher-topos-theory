module

public import HigherToposTheory.Chapter1.CoherentRealizationHoms
public import HigherToposTheory.Chapter4.NecklaceNormalForm
import all HigherToposTheory.Chapter3.CoherentRealizationCobaseChange

public section

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Realization of a monomorphism of simplicial sets is injective on
original label objects. -/
theorem coherentRealization_obj_injective_of_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] :
    Function.Injective (coherentRealization.map i).obj :=
  CoherentRealizationCobaseChange.injective_obj_realization_map i

/-- Realization of an original monomorphism embeds every original
enriched Hom simplicial set. -/
theorem coherentRealization_hom_mono_of_mono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (a b : coherentRealization.obj X) : Mono ((coherentRealization.map i).map a b) := by
  obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective X a
  obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective X b
  let a := vertex coherentRealization coherentRealizationObjectsIso x
  let b := vertex coherentRealization coherentRealizationObjectsIso y
  have h := mono_realizedHomMap_of_mono i x y
  let E := congrArg₂ (fun a b : coherentRealization.obj Y ↦ a ⟶[SSet.{u}] b)
    (vertex_map coherentRealization coherentRealizationObjectsIso i x)
    (vertex_map coherentRealization coherentRealizationObjectsIso i y)
  have : Mono (((coherentRealization.map i).map a b) ≫ eqToHom E) := h
  exact mono_of_mono _ (eqToHom E)

end HigherToposTheory
