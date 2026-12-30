module

import HigherToposTheory.Appendix.ProjectiveYonedaCommonModelChain
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.SlicePresentability

/-!
The inverse of projective strictification is a reflector for the walking-arrow
presheaves. Both coefficient diagrams returned with the common localization
still move along the original arrow in the ambient universe.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.categoricalEquivalences (exists_inverse_adjunctions fullyFaithful)
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace ProjectiveYonedaAmbientCommonModelExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev Index := realizationSingularCategory I
private abbrev P := EnrichedPresheaf SSet.{0} Index
private abbrev U := ForgetEnrichment SSet.{0}
private abbrev lift := PresheafAmbient.ambientLift.{0, 1}
private abbrev smallLift := SSet.uliftFunctor.{1, 0}
private abbrev K := lift.obj (smallLift.obj I)
private abbrev j := PresheafAmbient.yoneda.{0, 1} I

attribute [local instance] kanQuillenModelCategory
private local instance : ModelCategory P := (strictPresheafModel Index).model
private local instance : ModelCategory (U P) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment P

private abbrev X :=
  (SSet.uliftFunctor.{1, 1}).obj (ObjectPresentation.nerve.{0, 1} (BifibrantCategory P))

set_option backward.isDefEq.respectTransparency false in
private abbrev model := SimplicialModelCat.ofEnrichedOrdinaryModel.{0, 1, 0} P
  (strictPresheafModel_isCombinatorial_leftProper_simplicial Index).2.2

private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev source : K _⦋0⦌ := ULift.up (ULift.up (I.δ 1 edge))
private abbrev target : K _⦋0⦌ := ULift.up (ULift.up (I.δ 0 edge))

private abbrev coefficients (g : EnrichedFunctor SSet.{0} Index P)
    (hg : ∀ x, Bifibrant P (g.obj x)) : K ⟶ X :=
  ambientWeightedCoefficientDiagram.{0, 1, 0, 1} (M := P) I g hg

private theorem noReverseEdge (e : K.Edge target source) : False := by
  have h₀ : e.edge.down.down (0 : Fin 2) = 1 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down.down) e.src_eq
  have h₁ : e.edge.down.down (1 : Fin 2) = 0 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down.down) e.tgt_eq
  have hle : e.edge.down.down (0 : Fin 2) ≤ e.edge.down.down (1 : Fin 2) :=
    e.edge.down.down.down.toOrderHom.monotone (by decide)
  rw [h₀, h₁] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

private local instance : X.Quasicategory :=
  (quasicategory_ulift_iff _).2 (projectivePresheafNerve_quasicategory I)

private local instance : (smallLift.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance

private local instance : K.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance

private theorem movingOfAgrees {f d : K ⟶ X}
    (h : AreHomotopic f d) (hf : SimplicialMap.IsFullyFaithful d) :
    f.app (op ⦋0⦌) source ≠ f.app (op ⦋0⦌) target := by
  intro he
  obtain ⟨i⟩ := h.nonempty_iso_app source
  obtain ⟨k⟩ := h.nonempty_iso_app target
  obtain ⟨ff⟩ := hf.ordinary
  let m : (mapHomotopyCategory d).obj (HomotopyCategory.mk target) ⟶
      (mapHomotopyCategory d).obj (HomotopyCategory.mk source) :=
    k.inv ≫ eqToHom (congrArg HomotopyCategory.mk he.symm) ≫ i.hom
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage m)
  exact noReverseEdge e

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
example :
    ∃ (gM gN : EnrichedFunctor SSet.{0} Index P)
      (hM : ∀ x, Bifibrant P (gM.obj x)) (hN : ∀ x, Bifibrant P (gN.obj x))
      (_ : LeftBousfieldLocalization (U P)),
      model.IsJoinedTo model ∧
      (coefficients gM hM).app (op ⦋0⦌) source ≠ (coefficients gM hM).app (op ⦋0⦌) target ∧
      (coefficients gN hN).app (op ⦋0⦌) source ≠ (coefficients gN hN).app (op ⦋0⦌) target := by
  let s : X ⟶ PresheafAmbient.presheaves.{0, 1} I :=
    lift.map (projectiveYonedaStrictification I)
  let : (PresheafAmbient.presheaves.{0, 1} I).Quasicategory :=
    (quasicategory_ulift_iff _).2 (presheaves.quasicategory I)
  have hs : categoricalEquivalences s := ambientProjectiveStrictification_categoricalEquivalences I
  obtain ⟨L, hL, _, hAdj⟩ := exists_inverse_adjunctions hs
  have hP := strictPresheafModel_isCombinatorial_leftProper_simplicial Index
  have hChain : model.IsJoinedTo model :=
    (exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial (M := P) (N := P)
      hP.2.2 hP.2.2 hP.1 hP.1).1 ⟨𝟙 _, categoricalEquivalences.of_isIso _⟩
  have he : categoricalEquivalences (𝟙 X) := categoricalEquivalences.of_isIso _
  obtain ⟨_, _, _, _, gM, gN, hBifM, hBifN, _, _, loc, hGen, hCoeff, _⟩ :=
    exists_ambientCommonWeightedLocalization_of_presheafReflector (M := P) (N := P)
      I hP.2.2 hP.2.2 hP.1 hP.1 hAdj (fullyFaithful hs) he
  have hj : SimplicialMap.IsFullyFaithful j :=
    (isFullyFaithful_ulift_iff.{1, 1} (printedYonedaEmbedding I)).2
      (printedYonedaEmbedding_isFullyFaithful I)
  have hf := SimplicialMap.IsFullyFaithful.comp_of_quasicategories hj (fullyFaithful hL)
  rw [Category.comp_id] at hCoeff
  have hSecond := hCoeff.symm.trans hGen
  exact ⟨gM, gN, hBifM, hBifN, loc, hChain, movingOfAgrees hGen hf, movingOfAgrees hSecond hf⟩

end

end ProjectiveYonedaAmbientCommonModelExamples
