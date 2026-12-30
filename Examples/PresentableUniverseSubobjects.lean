module

import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseSubobjects

/-! The two Boolean points determine distinct monomorphisms in the enlargement. -/

open CategoryTheory
open HigherToposTheory.PresentableUniverseCore

namespace HigherToposTheory.Examples.PresentableUniverseSubobjects

noncomputable section

local instance : Fact (Cardinal.aleph0.{0}).IsRegular := Cardinal.fact_isRegular_aleph0

private abbrev Enlarged := (isContinuous.{0, 1} (Type 0) Cardinal.aleph0).FullSubcategory
private abbrev J : Type 0 ⥤ Enlarged := toContinuousPresheaves (Type 0) Cardinal.aleph0

private def point (b : Bool) : PUnit ⟶ Bool := ↾fun _ ↦ b

example :
    J.map (point true) ≠ J.map (point false) ∧
      ∀ b : Bool, ∃ (X Y : Type 0) (i : X ⟶ Y), Mono i ∧
        Nonempty (Arrow.mk (T := Enlarged) (J.map i) ≅ Arrow.mk (J.map (point b))) := by
  constructor
  · intro h
    have he := (fullyFaithful_toContinuousPresheaves (Type 0) Cardinal.aleph0).map_injective h
    exact Bool.noConfusion (congrArg (fun f : PUnit ⟶ Bool ↦ f PUnit.unit) he)
  · intro b
    let r : Bool ⟶ PUnit := ↾fun _ ↦ PUnit.unit
    have : IsSplitMono (J.map (point b)) := ⟨⟨J.map r, by
      rw [← J.map_comp, ← J.map_id]
      rfl⟩⟩
    exact exists_mono_arrowIso_of_mem_essImage.{0, 0, 1} (Type 0) Cardinal.aleph0 (J.map (point b))
      ⟨Bool, ⟨Iso.refl _⟩⟩

end

end HigherToposTheory.Examples.PresentableUniverseSubobjects
