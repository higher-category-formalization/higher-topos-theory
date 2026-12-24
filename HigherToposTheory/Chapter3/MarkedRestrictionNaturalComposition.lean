module

public import HigherToposTheory.Chapter3.MarkedRestrictionObjectComposition
public import HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
public import HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictionComposition
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false

/-- The existing composite-label restriction isomorphism is exactly
transport through the equality of the original marked diagrams. -/
theorem markedRestrictionCompositionIso_hom_eqToHom {A B C : SmallSimplicialCategory.{u}}
    (i : A ⟶ B) (j : B ⟶ C) (F : MarkedSimplicialPresheafDiagram C) :
    (markedRestrictionCompositionIso j i).hom.app F = eqToHom (restrict_obj_comp_eq i j F).symm := by
  apply marked_component_ext
  intro a
  have h₁ := markedRestrictionCompositionIso_component j i F a
  have h₂ := component_eqToHom (restrict_obj_comp_eq i j F).symm a
  let e : F.value (j.obj (i.obj a)) = F.value (j.obj (i.obj a)) :=
    congrArg (fun X ↦ X.value a) (restrict_obj_comp_eq i j F).symm
  have h₃ : eqToHom e = 𝟙 _ := by
    have he : e = rfl := Subsingleton.elim _ _
    rw [he, eqToHom_refl]
  exact h₁.trans (h₂.trans h₃).symm

end HigherToposTheory.MarkedSimplicialPresheafDiagram
