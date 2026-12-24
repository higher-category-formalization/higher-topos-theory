module

import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Small limits in presheaves on the walking arrow, through presentability

The presheaves on the walking arrow, in the ambient universe 2, are presentable
in the Book's sense (`IsPresentableQuasicategory`): they are their own
reflective localization, clause (5) of HTT Theorem 5.5.1.1. HTT Corollary
5.5.2.4 then supplies an actual limiting cone on the lifted Yoneda diagram,
whose endpoint images are distinct, and a final vertex.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.PresentableSmallLimits

noncomputable section

private abbrev A : SSet.{0} := nerve (Fin 2)
private abbrev P := PresheafAmbient.presheaves.{0, 2} A
private abbrev B := PresheafAmbient.ambientLift.{0, 2}.obj ((SSet.uliftFunctor.{1, 0}).obj A)

private instance : A.Quasicategory := inferInstanceAs (nerve (Fin 2)).Quasicategory
private instance : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
private instance : P.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

/-- The presheaves on the walking arrow are presentable in the Book's sense. -/
theorem presentable : IsPresentableQuasicategory.{0, 2} P := by
  have hid : SimplicialMap.IsFullyFaithful (𝟙 P) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (categoricalEquivalences.of_isIso _))).1
  have h51 := (isPresentableQuasicategory_tfae.{0, 2} P).out 5 1
  refine h51.1 ⟨A, inferInstance, 𝟙 P, 𝟙 P,
    isQuasicategoryLeftAdjoint_of_areHomotopic_id (AreHomotopic.refl _) (AreHomotopic.refl _),
    hid, Cardinal.aleph0, Cardinal.isRegular_aleph0, fun _ c hc ↦ ?_⟩
  have h : c ≫ ((𝟙 P) ≫ 𝟙 P) = c := by simp
  exact h.symm ▸ hc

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

/-- HTT Corollary 5.5.2.4 on the presentable presheaves: the moving Yoneda
diagram, with distinct endpoint images, extends to an actual limiting cone. -/
example :
    ∃ q : simplicialLeftCone B ⟶ P,
      simplicialLeftConeDiagram.app B ≫ q = d ∧ IsLimitDiagram q ∧
        (simplicialLeftConeDiagram.app B ≫ q).app (op ⦋0⦌) (a 0) ≠
          (simplicialLeftConeDiagram.app B ≫ q).app (op ⦋0⦌) (a 1) := by
  let : FunctorToTypes.Small.{0} A := fun _ ↦ inferInstance
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1, 0}).obj A) :=
    IndAmbient.small_lift A
  let : FunctorToTypes.Small.{0} B := IndAmbient.small_lift ((SSet.uliftFunctor.{1, 0}).obj A)
  obtain ⟨q, hq, hlim⟩ := (IsPresentableQuasicategory.exists_limitDiagram.{0, 2} presentable d)
  exact ⟨q, hq, hlim, hq.symm ▸ endpoints_ne⟩

/-- The presentable presheaves have a final vertex. -/
example : ∃ x : P _⦋0⦌, IsFinal P x := IsPresentableQuasicategory.exists_final.{0, 2} presentable

end

end HigherToposTheory.Examples.PresentableSmallLimits
