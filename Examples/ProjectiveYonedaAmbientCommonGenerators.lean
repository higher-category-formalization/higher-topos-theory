module

import HigherToposTheory.Appendix.ProjectiveYonedaAmbientCommonGenerators
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter6.SlicePresentability

/-!
Rectification of the lifted walking-arrow Yoneda diagram yields actual bifibrant enriched
coefficients. Their image of the original arrow still has distinct endpoints.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace ProjectiveYonedaAmbientCommonGeneratorExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev Index := realizationSingularCategory I
private abbrev P := EnrichedPresheaf SSet.{0} Index
private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev L := SSet.uliftFunctor.{2, 1}
private abbrev X := L.obj (U.obj I)
private abbrev j := L.map (projectiveYonedaDiagram I)

private local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
private local instance : ModelCategory P := (strictPresheafModel Index).model
private local instance : ModelCategory (ForgetEnrichment SSet.{0} P) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment P

private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev source : X _⦋0⦌ := ULift.up (ULift.up (I.δ 1 edge))
private abbrev target : X _⦋0⦌ := ULift.up (ULift.up (I.δ 0 edge))

private theorem noReverseEdge (e : X.Edge target source) : False := by
  have h₀ : e.edge.down.down (0 : Fin 2) = 1 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down.down) e.src_eq
  have h₁ : e.edge.down.down (1 : Fin 2) = 0 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down.down) e.tgt_eq
  have h : e.edge.down.down (0 : Fin 2) ≤ e.edge.down.down (1 : Fin 2) :=
    e.edge.down.down.down.toOrderHom.monotone (by decide)
  rw [h₀, h₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

set_option backward.isDefEq.respectTransparency false in
private theorem movingOfAgrees {f : X ⟶ L.obj (projectivePresheafNerve I)}
    (hf : AreHomotopic f j) : f.app (op ⦋0⦌) source ≠ f.app (op ⦋0⦌) target := by
  intro h
  let p := L.map (projectiveYonedaStrictification I)
  let Y := printedPresheaves I
  let : (U.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  let : X.Quasicategory := (quasicategory_ulift_iff (U.obj I)).2 inferInstance
  let : Y.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  have hEq : j ≫ p = L.map (printedYonedaEmbedding I) := by
    rw [← L.map_comp, projectiveYonedaDiagram_comp_strictification]
  have hComp : AreHomotopic (f ≫ p) (L.map (printedYonedaEmbedding I)) :=
    hEq ▸ hf.comp_right p
  obtain ⟨i⟩ := hComp.nonempty_iso_app source
  obtain ⟨k⟩ := hComp.nonempty_iso_app target
  obtain ⟨ff⟩ := ((isFullyFaithful_ulift_iff.{1, 2} (printedYonedaEmbedding I)).2
    (printedYonedaEmbedding_isFullyFaithful I)).ordinary
  let g : (mapHomotopyCategory (L.map (printedYonedaEmbedding I))).obj (HomotopyCategory.mk target) ⟶
      (mapHomotopyCategory (L.map (printedYonedaEmbedding I))).obj (HomotopyCategory.mk source) :=
    k.inv ≫ eqToHom (congrArg (fun x ↦ HomotopyCategory.mk (p.app (op ⦋0⦌) x)) h.symm) ≫ i.hom
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage g)
  exact noReverseEdge e

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
example :
    ∃ (g : EnrichedFunctor SSet.{0} Index P)
      (hg : ∀ x, SplitUniverseQuillen.Bifibrant P (g.obj x)),
      let f : X ⟶ L.obj (projectivePresheafNerve I) :=
        ambientWeightedCoefficientDiagram.{0, 1, 0, 2} (M := P) I g hg
      AreHomotopic f j ∧ f.app (op ⦋0⦌) source ≠ f.app (op ⦋0⦌) target := by
  have hP := strictPresheafModel_isCombinatorial_leftProper_simplicial Index
  obtain ⟨g, hg, h⟩ := exists_ambientBifibrantCoefficients_of_combinatorial.{0, 1, 0, 2}
    (D := P) (K := I) hP.2.2 hP.1 j
  exact ⟨g, hg, h, movingOfAgrees h⟩


-- The inverse of lifted strictification is a chosen reflector on this small site.
-- Its common coefficients on both sides of the identity equivalence still move.
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
example :
    let Y := PresheafAmbient.presheaves.{0, 2} I
    let Z := L.obj (projectivePresheafNerve I)
    let p : Z ⟶ Y := L.map (projectiveYonedaStrictification I)
    PresheafAmbient.AdmitsSmallColimits.{0} Z ∧
    ∃ l : Y ⟶ Z, IsQuasicategoryLeftAdjoint l p ∧
      ∃ (g₁ g₂ : EnrichedFunctor SSet.{0} Index P)
        (h₁ : ∀ x, SplitUniverseQuillen.Bifibrant P (g₁.obj x))
        (h₂ : ∀ x, SplitUniverseQuillen.Bifibrant P (g₂.obj x)),
        let f₁ : X ⟶ Z := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} (M := P) I g₁ h₁
        let f₂ : X ⟶ Z := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} (M := P) I g₂ h₂
        AreHomotopic f₁ f₂ ∧
          f₁.app (op ⦋0⦌) source ≠ f₁.app (op ⦋0⦌) target ∧
          f₂.app (op ⦋0⦌) source ≠ f₂.app (op ⦋0⦌) target := by
  let Y := PresheafAmbient.presheaves.{0, 2} I
  let Z := L.obj (projectivePresheafNerve I)
  let p : Z ⟶ Y := L.map (projectiveYonedaStrictification I)
  have hP := strictPresheafModel_isCombinatorial_leftProper_simplicial Index
  let : (projectivePresheafNerve I).Quasicategory := projectivePresheafNerve_quasicategory I
  let : Z.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (printedPresheaves I).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : Y.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have hp : categoricalEquivalences p := ambientProjectiveStrictification_categoricalEquivalences.{0, 2} I
  obtain ⟨l, hpl, hlp⟩ := (categoricalEquivalences_iff_exists_inverse p).1 hp
  have hAdj : IsQuasicategoryLeftAdjoint l p :=
    adjunction_of_equivalence_and_inverse (categoricalEquivalences.fullyFaithful hp)
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hlp.symm)
  have hYon : j ≫ p = PresheafAmbient.yoneda.{0, 2} I :=
    ambientProjectiveYoneda_comp_strictification.{0, 2} I
  have hl : AreHomotopic (PresheafAmbient.yoneda.{0, 2} I ≫ l) j := by
    rw [← hYon, Category.assoc, ← Category.comp_id j]
    exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hpl).comp_left j
  obtain ⟨g₁, g₂, b₁, b₂, -, -, h₁, h₁₂⟩ :=
    exists_commonAmbientBifibrantCoefficients_of_reflector.{0, 1, 0, 1, 0, 2}
      (M := P) (N := P) hP.2.2 hP.2.2 hP.1 hP.1 (K := I) l (𝟙 Z)
  let f₁ : X ⟶ Z := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} (M := P) I g₁ b₁
  let f₂ : X ⟶ Z := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} (M := P) I g₂ b₂
  have h : AreHomotopic f₁ f₂ := by
    change AreHomotopic (f₁ ≫ 𝟙 Z) f₂ at h₁₂
    rwa [Category.comp_id] at h₁₂
  have hRef : HasPresheafLocalization.{0, 2} Z :=
    hasPresheafLocalization_ambientBifibrantNerve.{0, 1, 0, 2} (D := P) hP.2.2 hP.1
  have he : categoricalEquivalences (𝟙 Z) := categoricalEquivalences.of_isIso (𝟙 Z)
  obtain ⟨hColimits, -⟩ := exists_commonAmbientBifibrantCoefficients.{0, 1, 0, 1, 0, 2}
    (M := P) (N := P) hP.2.2 hP.2.2 hP.1 hP.1 hRef (e := 𝟙 Z) he
  exact ⟨@hColimits, l, hAdj, g₁, g₂, b₁, b₂, h, movingOfAgrees (h₁.trans hl),
    movingOfAgrees (h.symm.trans (h₁.trans hl))⟩

end
end ProjectiveYonedaAmbientCommonGeneratorExamples
