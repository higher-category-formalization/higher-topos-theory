module

public import HigherToposTheory.Chapter3.MarkedRelativeRefinedExtension
public import HigherToposTheory.Chapter3.MarkedBergnerCofibrationObjects
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedExtension
import all HigherToposTheory.Chapter3.MarkedRelativeRefinedValues
import all HigherToposTheory.Chapter3.MarkedPresheafPresentability
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

public section

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory.JoyalBergner

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem isIso_relativeValue {A B : SmallSimplicialCategory.{u}}
    (i : A ⟶ B) (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
    (p : F ⟶ (restrict i).obj G) (hp : ∀ a, IsIso (component p a)) (b : B) :
    IsIso (relativeRefinedValue i G F p b).2 := by
  unfold relativeRefinedValue
  by_cases h : ∃ a, i.obj a = b
  · rw [dite_eq_left h]
    change IsIso (component p h.choose ≫ eqToHom (congrArg G.value h.choose_spec))
    let := hp h.choose
    infer_instance
  · rw [dite_eq_right h]
    exact IsIso.id _

/-- A specified isomorphism of the old marked restriction extends to an
isomorphism after making the new diagram's old restriction literally
equal to the prescribed diagram. -/
theorem exists_markedRelativeIso {A B : SmallSimplicialCategory.{u}}
    (i : A ⟶ B) (hi : weakSaturation.{u} bergnerGenerators i)
    (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
    (e : F ≅ (restrict i).obj G) :
    ∃ (H : MarkedSimplicialPresheafDiagram B) (f : H ≅ G) (h : (restrict i).obj H = F),
      eqToHom h.symm ≫ (restrict i).map f.hom = e.hom := by
  have he (a : A) : IsIso (component e.hom a) := by
    change IsIso ((evaluate a).map e.hom)
    infer_instance
  have hp : projectiveTrivialFibrations A e.hom := by
    intro a
    let := he a
    exact (MarkedSSet.cofibrations.rlp).of_isIso _
  obtain ⟨H, q, h, hobj, _, hmap, hcomp⟩ :=
    exists_relativeMarkedRefinement_with_components i G F e.hom hi
      (weakSaturation_bergnerGenerators_injective_obj i hi) hp
  let : IsIso q := isIso_of_markedComponents q (fun b ↦ by
    rw [hcomp]
    let := isIso_relativeValue i G F e.hom he b
    infer_instance)
  exact ⟨H, asIso q, h, hmap⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
