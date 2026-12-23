module

import HigherToposTheory.Chapter5.PresheafLocalizationLimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
The presheaves on the walking arrow, in a larger ambient universe, are their
own reflective localization. The lifted Yoneda diagram has distinct
endpoints, and it receives an actual limiting cone. The empty limit yields a
final vertex of the same presheaf quasicategory.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresheafLocalizationLimits

noncomputable section

private abbrev A : SSet.{0} := nerve (Fin 2)
private abbrev P := PresheafAmbient.presheaves.{0, 2} A
private abbrev B := PresheafAmbient.ambientLift.{0, 2}.obj ((SSet.uliftFunctor.{1, 0}).obj A)

private instance : A.Quasicategory := inferInstanceAs (nerve (Fin 2)).Quasicategory
private instance : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
private instance : P.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

private theorem localization : HasPresheafLocalization.{0, 2} P := by
  have hid : SimplicialMap.IsFullyFaithful (𝟙 P) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  exact ⟨A, inferInstance, 𝟙 P, 𝟙 P,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (AreHomotopic.refl _) (AreHomotopic.refl _), hid⟩

private abbrev d : B ⟶ P := PresheafAmbient.yoneda.{0, 2} A
private abbrev a (i : Fin 2) : B _⦋0⦌ := ULift.up (ULift.up (nerveEquiv.symm i))

set_option backward.isDefEq.respectTransparency false in
private theorem endpoints_ne : d.app (op ⦋0⦌) (a 0) ≠ d.app (op ⦋0⦌) (a 1) := by
  intro h
  have he := congrArg ULift.down h
  change (printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm 0)) =
    (printedYonedaEmbedding A).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm 1)) at he
  let : ((SSet.uliftFunctor.{1, 0}).obj A).Quasicategory :=
    (quasicategory_ulift_iff A).2 inferInstance
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful A).ordinary
  let F := mapHomotopyCategory (printedYonedaEmbedding A)
  let e : F.obj (HomotopyCategory.mk (ULift.up (nerveEquiv.symm 1))) ⟶
      F.obj (HomotopyCategory.mk (ULift.up (nerveEquiv.symm 0))) :=
    eqToHom (congrArg HomotopyCategory.mk he.symm)
  obtain ⟨edge, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage e)
  let f := edge.edge.down
  have h₀ : f.obj 0 = (1 : Fin 2) := congrArg (fun z ↦ z.down.obj 0) edge.src_eq
  have h₁ : f.obj 1 = (0 : Fin 2) := congrArg (fun z ↦ z.down.obj 0) edge.tgt_eq
  have hle := leOfHom (f.map' 0 1)
  change f.obj 0 ≤ f.obj 1 at hle
  rw [h₀, h₁] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

/-- The actual joined cone extends the moving Yoneda diagram, whose endpoint
images remain distinct in the larger ambient universe. -/
example :
    ∃ q : simplicialLeftCone B ⟶ P,
      simplicialLeftConeDiagram.app B ≫ q = d ∧ IsLimitDiagram q ∧
        (simplicialLeftConeDiagram.app B ≫ q).app (op ⦋0⦌) (a 0) ≠
          (simplicialLeftConeDiagram.app B ≫ q).app (op ⦋0⦌) (a 1) := by
  let : FunctorToTypes.Small.{0} A := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1, 0}).obj A) :=
    IndAmbient.small_lift A
  let : FunctorToTypes.Small.{0} B := IndAmbient.small_lift ((SSet.uliftFunctor.{1, 0}).obj A)
  obtain ⟨q, hq, hlim⟩ := localization.exists_limitDiagram d
  exact ⟨q, hq, hlim, hq.symm ▸ endpoints_ne⟩

/-- The limit of the literal empty diagram has its final vertex in the same
presheaf quasicategory as the moving diagram. -/
example :
    ∃ q : simplicialLeftCone (⊥_ SSet.{2}) ⟶ P,
      simplicialLeftConeDiagram.app _ ≫ q = initial.to P ∧ IsLimitDiagram q ∧
        IsFinal P (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)) :=
  localization.exists_limitDiagram_empty

end

end HigherToposTheory.Examples.PresheafLocalizationLimits
