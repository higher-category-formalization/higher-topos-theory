module

import HigherToposTheory.Appendix.ProjectiveYonedaAmbientDerivedCounit
import HigherToposTheory.Appendix.ProjectiveYonedaAmbientQuillenChain
import HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import all HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable

/-!
The actual weighted realization of the walking arrow's enriched Yoneda diagram
has invertible derived counits. The ambient reflector is an inverse of the
lifted projective strictification. The coefficient action moves between distinct
vertices in that ambient nerve.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open CombinatorialModelPresentability EnrichedModel EnrichedPresheafEmbeddingComplete PresheafModels
open EnrichedPresheafWeightedRealization
open SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace ProjectiveYonedaAmbientDerivedCounitExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev B := realizationSingularCategory I
private abbrev P := EnrichedPresheaf SSet.{0} B
private abbrev lift := PresheafAmbient.ambientLift.{0, 2}
private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev source : I _⦋0⦌ := I.δ 1 edge
private abbrev target : I _⦋0⦌ := I.δ 0 edge

attribute [local instance] kanQuillenModelCategory

private local instance : ModelCategory P := (strictPresheafModel B).model
private local instance : ModelCategory (ForgetEnrichment SSet.{0} P) :=
  transportModelToForgetEnrichment P

private abbrev g := enrichedYonedaEmbedding B
private abbrev tensor := selfEnrichedTensors SSet.{0}
private abbrev cotensor :=
  selfEnrichedCotensors kanQuillen_isMonoidalModelCategory.{0}.tensorRight_isLeftAdjoint
private abbrev T : EnrichedTensors SSet.{0} P := EnrichedFunctorCategory.diagramTensors tensor
private abbrev S : EnrichedCotensors SSet.{0} P := EnrichedFunctorCategory.diagramCotensors cotensor

private local instance : HasColimitsOfSize.{0, 0} P :=
  EnrichedFunctorCategory.hasColimitsOfSize_of_cotensors cotensor

private theorem hP : IsSimplicialModelCategory.{0} P :=
  (strictPresheafModel_isCombinatorial_leftProper_simplicial B).2.2

private theorem hBif (x : B) : Bifibrant P (g.obj x) :=
  ⟨(isCofibrant_forgetEnrichment_iff P _).2 ((canonicalYoneda I).obj x).property.2.1,
   (isFibrant_forgetEnrichment_iff P _).2 ((canonicalYoneda I).obj x).property.2.2⟩

private theorem hCof (x : B) : IsCofibrant (g.obj x) :=
  (isCofibrant_forgetEnrichment_iff P _).1 (hBif x).1

private theorem nativeCoefficients :
    projectiveYonedaCoefficientDiagram I g hBif = projectiveYonedaDiagram I := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl)
  intro a b
  change _ ≫ eqToHom _ = (_ ≫ _) ≫ 𝟙 _
  simp only [eqToHom_refl, Category.comp_id]
  rfl

private abbrev coefficients := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} I g hBif

private theorem coefficients_eq : coefficients = lift.map (projectiveYonedaDiagram I) :=
  congrArg lift.map nativeCoefficients

private theorem printedEndpoints_distinct :
    (printedYonedaEmbedding I).app (op ⦋0⦌) (ULift.up source) ≠
      (printedYonedaEmbedding I).app (op ⦋0⦌) (ULift.up target) := by
  intro h
  let : ((SSet.uliftFunctor.{1, 0}).obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  let m : (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up target)) ⟶
      (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up source)) :=
    eqToHom (congrArg HomotopyCategory.mk h.symm)
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage m)
  have h₀ : e.edge.down (0 : Fin 2) = 1 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.src_eq
  have h₁ : e.edge.down (1 : Fin 2) = 0 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.tgt_eq
  have hle : e.edge.down (0 : Fin 2) ≤ e.edge.down (1 : Fin 2) :=
    e.edge.down.down.toOrderHom.monotone (by decide)
  rw [h₀, h₁] at hle
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) hle

set_option backward.isDefEq.respectTransparency false in
private theorem walkingArrowDerivedCounits :
    IsIso (realization_isQuillen_for_strictPresheafModel T g hP hCof).derivedAdjunction.counit ∧
    IsIso (realizationQuillenOnForgetEnrichment I T S g hP hCof).derivedAdjunction.counit ∧
    coefficients.app (op ⦋0⦌) (ULift.up (ULift.up source)) ≠
      coefficients.app (op ⦋0⦌) (ULift.up (ULift.up target)) := by
  let X := lift.obj (projectivePresheafNerve I)
  let Y := PresheafAmbient.presheaves.{0, 2} I
  let s := lift.map (projectiveYonedaStrictification I)
  let : X.Quasicategory := (quasicategory_ulift_iff _).2 (projectivePresheafNerve_quasicategory I)
  let : Y.Quasicategory := (quasicategory_ulift_iff _).2 (presheaves.quasicategory I)
  have hs : categoricalEquivalences s := ambientProjectiveStrictification_categoricalEquivalences I
  obtain ⟨L, hsL, hLs⟩ := (categoricalEquivalences_iff_exists_inverse s).1 hs
  have hsL := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hsL
  have hLs := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hLs
  have hAdj := isQuasicategoryLeftAdjoint_of_areHomotopic_id hLs hsL
  have hFullFaithful := (SimplicialMap.isGeometricEquivalence_iff _).1
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 hs)
  have hGen : AreHomotopic coefficients (PresheafAmbient.yoneda.{0, 2} I ≫ L) := by
    rw [coefficients_eq, ← ambientProjectiveYoneda_comp_strictification I, Category.assoc]
    simpa only [Category.comp_id] using (hsL.comp_left (lift.map (projectiveYonedaDiagram I))).symm
  obtain ⟨h, hU⟩ := ambientWeightedDerivedCounits_of_presheafReflector.{0, 1, 0, 2}
    I T S g hP hCof hBif hAdj hFullFaithful.1 hGen
  refine ⟨h, hU, ?_⟩
  rw [coefficients_eq]
  intro he
  have hPrint := congrArg (s.app (op ⦋0⦌)) he
  change (lift.map (projectiveYonedaDiagram I) ≫ s).app (op ⦋0⦌) _ =
    (lift.map (projectiveYonedaDiagram I) ≫ s).app (op ⦋0⦌) _ at hPrint
  rw [ambientProjectiveYoneda_comp_strictification] at hPrint
  exact printedEndpoints_distinct (congrArg ULift.down hPrint)

private def projectiveEndpoint : SimplicialModelCat.{0, 1} :=
  ⟨P, forgetIsSimplicialModel hP⟩

private abbrev originalNerveLift :=
  (SSet.uliftFunctor.{1, 1}).obj projectiveEndpoint.bifibrantNerve

set_option backward.isDefEq.respectTransparency false in
/-- The actual enriched Yoneda coefficients move between the two vertices. The weighted span
gives a chain on the original carriers. The ambient criterion also joins these carriers through
their object presentations and recovers an equivalence of the original nerves. -/
example : projectiveEndpoint.IsJoinedTo projectiveEndpoint ∧
    (∃ f : originalNerveLift ⟶ originalNerveLift, categoricalEquivalences f) ∧
    coefficients.app (op ⦋0⦌) (ULift.up (ULift.up source)) ≠
      coefficients.app (op ⦋0⦌) (ULift.up (ULift.up target)) := by
  obtain ⟨_, hCounit, hMove⟩ := walkingArrowDerivedCounits
  let q := realizationQuillenOnForgetEnrichment I T S g hP hCof
  have : IsIso q.derivedAdjunction.counit := hCounit
  obtain ⟨hFull, hFaithful⟩ := q.rightDerived_full_and_faithful_of_isIso_counit
    (fun _ ↦ inferInstance)
  let H := (weakEquivalences (ForgetEnrichment SSet.{0} P)).Localization
  let E : H ≌ H := CategoryTheory.Equivalence.refl
  obtain ⟨loc, _, _, _, hLoc, _, hQuillen⟩ :=
    exists_commonWeightedLocalization I T S g hP hCof T S g hP hCof
      (strictPresheafModel_isCombinatorial_leftProper_simplicial B).1
      E (Functor.rightUnitor q.leftDerived) hFull hFaithful
  obtain ⟨qM, qN, eM, eN, _⟩ := hQuillen
  have hSimp := forgetIsSimplicialModel hP
  have hComb := (strictPresheafModel_isCombinatorial_leftProper_simplicial B).1
  have hAmbient := (exists_categoricalEquivalence_iff_isJoinedTo_of_combinatorial_in_ambient.{0, 1, 0, 0}
    hP hP hComb hComb).1 ⟨𝟙 _, categoricalEquivalences.of_isIso _⟩
  obtain ⟨f, hf⟩ := hAmbient.exists_categoricalEquivalence
  exact ⟨isJoinedTo_of_localizedWeightedRealizations I T S g T S g hSimp hSimp loc hLoc
    ⟨qM, qN, eM, eN⟩,
    ⟨(SSet.uliftFunctor.{1, 1}).map f, categoricalEquivalences_uliftFunctor_map hf⟩,
    hMove⟩

-- Exercise the common-localization receiver with a target whose object and
-- ordinary Hom universes both exceed those of the projective source.
section LargerModel

open PresheafPresentabilityUniversal (admitsSmallColimits_ambientPresheaves)

variable {M : Type 3} [Category.{2} M] [EnrichedOrdinaryCategory SSet.{0} M] [ModelCategory M]
  [HasColimitsOfShape (Discrete B) M] [HasColimitsOfShape (Discrete (B × B)) M] [HasCoequalizers M]

private local instance : ModelCategory (ForgetEnrichment SSet.{0} M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M

private abbrev X :=
  (SSet.uliftFunctor.{3, 3}).obj (ObjectPresentation.nerve.{0, 3} (BifibrantCategory M))

set_option backward.isDefEq.respectTransparency false in
example (TM : EnrichedTensors SSet.{0} M) (SM : EnrichedCotensors SSet.{0} M)
    (gM : EnrichedFunctor SSet.{0} B M) (hM : IsSimplicialModelCategory.{0} M)
    (hComb : IsCombinatorialModelCategory.{0} M) (hgM : ∀ x, IsCofibrant (gM.obj x))
    (hBifM : ∀ x, Bifibrant M (gM.obj x))
    {L : PresheafAmbient.presheaves.{0, 3} I ⟶ X (M := M)}
    {R : X (M := M) ⟶ PresheafAmbient.presheaves.{0, 3} I}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hGen : AreHomotopic (ambientWeightedCoefficientDiagram.{0, 3, 2, 3} I gM hBifM)
      (PresheafAmbient.yoneda.{0, 3} I ≫ L)) :
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} P),
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment I TM SM gM hM hgM).leftDerivedInverted := by
  obtain ⟨_, ⟨ff⟩⟩ := ambientWeightedDerivedRightFullyFaithful_of_presheafReflector.{0, 3, 2, 3}
    I TM SM gM hM hgM hBifM hAdj hR hGen
  have hColimits : PresheafAmbient.AdmitsSmallColimits.{0} (X (M := M)) :=
    hAdj.admitsSmallColimits hR (admitsSmallColimits_ambientPresheaves.{0, 3} I)
  have he : categoricalEquivalences (𝟙 (X (M := M))) := categoricalEquivalences.of_isIso _
  have hCoeff : AreHomotopic
      (ambientWeightedCoefficientDiagram.{0, 3, 2, 3} I gM hBifM ≫ 𝟙 (X (M := M)))
      (ambientWeightedCoefficientDiagram.{0, 3, 2, 3} I gM hBifM) := by
    rw [Category.comp_id]
    exact AreHomotopic.refl _
  obtain ⟨loc, hW, _⟩ := exists_ambientCommonWeightedLocalization I TM SM gM hM hgM
    TM SM gM hM hgM hComb hBifM hBifM he hColimits hCoeff ff.full ff.faithful
  exact ⟨loc, hW⟩

end LargerModel

end

end ProjectiveYonedaAmbientDerivedCounitExamples
