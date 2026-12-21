module

import all HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter4.SpacesColimitExistence

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory HigherToposTheory.PresheafAmbient

universe u

/-- This larger target admits colimits with the original size bound. -/
theorem largeSpaces_admitsOriginalSmallColimits : AdmitsSmallColimits.{u} largeSpaces.{u} := by
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
    let : Small.{u} (K.obj n) := hK n
    exact Small.mk' ((equivShrink (K.obj n)).trans Equiv.ulift.{u + 1}.symm)
  exact exists_colimitDiagram_spaces d

/-- The target falls outside the original ambient universe even up to simplicial isomorphism. -/
theorem largeSpaces_notLiftOfOriginalTarget :
    ¬ ∃ C : SSet.{u + 1}, Nonempty (largeSpaces.{u} ≅ (SSet.uliftFunctor.{u + 2, u + 1}).obj C) := by
  rintro ⟨C, ⟨e⟩⟩
  exact not_small_largeSpaces.{u} (Small.mk' ((e.app (op ⦋0⦌)).toEquiv.trans Equiv.ulift))

/-- Apply the equivalence to the literal precomposition map at the larger target. -/
example (A : SSet.{u}) :
    categoricalEquivalences
      ((colimitPreservingFunctors.{u, u + 2} A largeSpaces.{u}).ι ≫
        (pre ((SSet.uliftFunctor.{u + 2, u + 1}).map (printedYonedaEmbedding A))).app largeSpaces.{u}) := by
  rw [← yonedaRestriction_eq A largeSpaces.{u}]
  exact categoricalEquivalences_yonedaRestriction A largeSpaces_admitsOriginalSmallColimits

namespace PresheafAmbientExamples

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev P := PresheafAmbient.presheaves.{0, 2} A
private abbrev oldSource := (SSet.uliftFunctor.{1, 0}).obj A
private abbrev source := (SSet.uliftFunctor.{2, 1}).obj oldSource
private abbrev F := SSet.uliftFunctor.{2, 1}

private def identityDiagram : (colimitPreservingFunctors.{0, 2} A P : SSet.{2}) _⦋0⦌ := by
  let x := functionSpaceVertexEquiv P P (𝟙 P)
  refine ⟨x, ?_⟩
  unfold colimitPreservingFunctors
  rw [mem_fullSubcategory_obj_zero]
  change PreservesSmallColimits.{0} ((functionSpaceVertexEquiv P P).symm x)
  rw [Equiv.symm_apply_apply]
  intro K small q hq
  exact (congrArg (fun c : simplicialRightCone K ⟶ P ↦ IsColimitDiagram c) (Category.comp_id q)).mpr hq

private def oldEdge : (Δ[1] : SSet.{1}) ⟶ oldSource :=
  (LeanFormalizations.Quasicategories.uliftStdIso.{0, 1} ⦋1⦌).inv

private def ambientEdge : (Δ[1] : SSet.{2}) ⟶ source :=
  (LeanFormalizations.Quasicategories.uliftStdIso.{1, 2} ⦋1⦌).inv ≫ F.map oldEdge

/-- At the identity diagram, ambient restriction takes the walking arrow
to the lift of the original Yoneda arrow. -/
example :
    ambientEdge ≫ (functionSpaceVertexEquiv source P).symm
        ((yonedaRestriction.{0, 2} A P).app (op ⦋0⦌) identityDiagram) =
      (LeanFormalizations.Quasicategories.uliftStdIso.{1, 2} ⦋1⦌).inv ≫
        F.map (oldEdge ≫ printedYonedaEmbedding A) := by
  have h := functionSpaceVertexEquiv_pre (yoneda.{0, 2} A) (𝟙 P)
  unfold yonedaRestriction
  change ambientEdge ≫ (functionSpaceVertexEquiv source P).symm
      (((pre (yoneda.{0, 2} A)).app P).app (op ⦋0⦌) identityDiagram.val) = _
  have hId : identityDiagram.val = functionSpaceVertexEquiv P P (𝟙 P) := by
    unfold identityDiagram
    rfl
  rw [hId, h, Equiv.symm_apply_apply, Category.comp_id, ambientEdge, Category.assoc, F.map_comp]

end

end PresheafAmbientExamples
