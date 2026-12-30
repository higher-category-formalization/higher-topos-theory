module

import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementCoreConstruction

/-! The continuous presheaf enlargement of `Type 0` in `Type 1`. -/

open CategoryTheory
open HigherToposTheory.PresentableUniverseCore
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.Examples.PresentableUniverseCore

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0
local instance : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
  ⟨Cardinal.IsRegular.lift Fact.out⟩

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

example : IsCardinalLocallyPresentable Enlarged (Cardinal.lift.{1} Cardinal.aleph0.{0}) :=
  isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

example :
    (∃ f g : J.obj PUnit ⟶ J.obj Bool, f ≠ g) ∧
      ∃ (I : Type 1) (_ : SmallCategory I)
        (_ : IsCardinalFiltered I (Cardinal.lift.{1} Cardinal.aleph0.{0})),
        Nonempty (J.essImage.ColimitOfShape I (J.obj Bool)) := by
  constructor
  · let f : PUnit ⟶ Bool := ↾fun _ ↦ true
    let g : PUnit ⟶ Bool := ↾fun _ ↦ false
    refine ⟨J.map f, J.map g, fun h ↦ ?_⟩
    have e := (fullyFaithful_toContinuousPresheaves (Type 0) Cardinal.aleph0).map_injective h
    exact Bool.noConfusion (congrArg (fun k : PUnit ⟶ Bool ↦ k PUnit.unit) e)
  · obtain ⟨I, _, _, ⟨p⟩⟩ :=
      exists_cardinalFilteredCoreImagePresentation (Type 0) Cardinal.aleph0 (J.obj Bool)
    refine ⟨I, inferInstance, inferInstance, ⟨p.ofLE ?_⟩⟩
    rintro _ ⟨A⟩
    exact ⟨(inclusion (Type 0) Cardinal.aleph0).obj A, ⟨Iso.refl _⟩⟩

example : Limits.PreservesColimitsOfSize.{0, 0} J :=
  preservesColimitsOfSize_toContinuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0

example :
    letI := isCardinalLocallyPresentable_continuousPresheaves.{0, 0} (Type 0) Cardinal.aleph0
    ∃ h : SharedSmallCore J, h.rank = Cardinal.aleph0 :=
  ⟨sharedSmallCore.{0, 0} (Type 0) Cardinal.aleph0, sharedSmallCore_rank.{0, 0} (Type 0) Cardinal.aleph0⟩

end

end HigherToposTheory.Examples.PresentableUniverseCore
