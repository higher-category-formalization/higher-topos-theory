module

public import HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import all HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import all HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter6.SliceTopoi
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The derived weighted counit from an ambient presheaf reflector

Toward the converse in HTT A.3.7.7, a chosen reflector out of the lifted printed
presheaves identifies the total derived weighted realization on the original
model. The coherent comparison on the original Yoneda generators suffices at
the presheaves' original smallness bound.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalClosed SSet
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.EnrichedPresheafWeightedRealization
open HigherToposTheory.PresheafPresentabilityUniversal (admitsSmallColimits_ambientPresheaves)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v a t

set_option backward.isDefEq.respectTransparency false

private theorem isIso_counit_of_reflector_comparison
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {F : A ⥤ B} {G : B ⥤ A} {L : C ⥤ D} {R : D ⥤ C}
    (adj : F ⊣ G) (reflector : L ⊣ R) [R.Full] [R.Faithful]
    (source : A ≌ C) (target : D ≌ B)
    (comparison : F ≅ (source.functor ⋙ L) ⋙ target.functor) :
    IsIso adj.counit := by
  let reference :=
    ((source.toAdjunction.comp reflector).comp target.toAdjunction).ofNatIsoLeft comparison.symm
  have : IsIso reference.counit := reference.counit_isIso_of_R_fully_faithful
  let rightComparison := reference.rightAdjointUniq adj
  have h : IsIso (Functor.whiskerRight rightComparison.hom F ≫ adj.counit) := by
    rw [Adjunction.rightAdjointUniq_hom_counit]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 h

attribute [local instance] kanQuillenModelCategory

local notation "Index" => realizationSingularCategory
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment SSet.{u}

variable (K : SSet.{u}) {M : Type v}
  [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [HasColimitsOfShape (Discrete (Index K)) M]
  [HasColimitsOfShape (Discrete (Index K × Index K)) M] [HasCoequalizers M]

local instance : ModelCategory (Pr (Index K)) := (strictPresheafModel (Index K)).model
local instance : ModelCategory (U (Pr (Index K))) :=
  transportModelToForgetEnrichment (Pr (Index K))
local instance : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M

variable (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
  (g : EnrichedFunctor SSet.{u} (Index K) M) (hM : IsSimplicialModelCategory.{u} M)
  (hg : ∀ x, IsCofibrant (g.obj x)) (hBif : ∀ x, Bifibrant M (g.obj x))

set_option hygiene false in
local notation "P'" => PresheafAmbient.presheaves.{u, max (u + 1) v t} K
set_option hygiene false in
local notation "X'" => (SSet.uliftFunctor.{max (u + 1) v t, max u v}).obj
  (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))
set_option hygiene false in
local notation "q" => realization_isQuillen_for_strictPresheafModel T g hM hg
set_option hygiene false in
local notation "qU" => realizationQuillenOnForgetEnrichment K T S g hM hg

variable {L : P' ⟶ X'} {R : X' ⟶ P'}
  (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
  (hGenerators : AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, t} K g hBif)
    (PresheafAmbient.yoneda.{u, max (u + 1) v t} K ≫ L))

include hAdj hR hGenerators in
set_option maxHeartbeats 1600000 in
/-- A reflector agreeing with the actual weighted generators identifies the derived counit
on the original ordinary model and on the forget-enrichment model used by common localization. -/
theorem ambientWeightedDerivedCounits_of_presheafReflector :
    IsIso (q).derivedAdjunction.counit ∧ IsIso (qU).derivedAdjunction.counit := by
  let H := liftedWeightedAdjunction K T S g hM hg
  let := H.sourceQuasicategory
  let := H.targetQuasicategory
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  let F := ambientWeightedTransition.{u, v, a, t} K f
  let lift := PresheafAmbient.ambientLift.{u, max (u + 1) v t}
  let j := lift.map (projectiveYonedaDiagram K)
  let s := lift.map (projectiveYonedaStrictification K)
  have hs : categoricalEquivalences s := ambientProjectiveStrictification_categoricalEquivalences K
  let : (lift.obj (projectivePresheafNerve K)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (projectivePresheafNerve_quasicategory K)
  let : (P').Quasicategory := (quasicategory_ulift_iff _).2 (presheaves.quasicategory K)
  let : (X').Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  obtain ⟨r, sr, rs⟩ := (categoricalEquivalences_iff_exists_inverse s).1 hs
  have hr : categoricalEquivalences r := (categoricalEquivalences_iff_exists_inverse r).2 ⟨s, rs, sr⟩
  have hRecover : AreHomotopic (s ≫ (r ≫ F)) F := by
    have hsr : AreHomotopic (s ≫ r) (𝟙 _) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 sr
    simpa only [Category.assoc, Category.id_comp] using hsr.comp_right F
  have hColimits : PresheafAmbient.AdmitsSmallColimits.{u} X' :=
    hAdj.admitsSmallColimits hR (admitsSmallColimits_ambientPresheaves.{u, max (u + 1) v t} K)
  have hPreserves : PresheafAmbient.PreservesSmallColimits.{u} F :=
    ambientWeightedTransition_preservesSmallColimits.{u, v, a, t} K T S g hM hg hf
  have hRestr : AreHomotopic (PresheafAmbient.yoneda K ≫ (r ≫ F))
      (PresheafAmbient.yoneda K ≫ L) := by
    rw [← ambientProjectiveYoneda_comp_strictification K, Category.assoc, Category.assoc]
    refine (hRecover.comp_left j).trans ?_
    exact (ambientWeightedYoneda_areHomotopic.{u, v, a, t} K T S g hM hg hBif hf).trans
      (by simpa only [← Category.assoc, ambientProjectiveYoneda_comp_strictification] using hGenerators)
  have hExtension := (isFreeCocompletion_yoneda.{u, max (u + 1) v t} K).areHomotopic_of_comp
    (fun {_} hK d ↦ @hColimits _ hK d)
    (fun {_} hK c hc ↦ by
      rw [← Category.assoc]
      exact @hPreserves _ hK _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hr c).2 hc))
    (fun {_} _ c hc ↦ hAdj.isColimitDiagram_comp c hc) hRestr
  obtain ⟨θ⟩ := homotopyCategoryComparison (hRecover.symm.trans (hExtension.comp_left s))
  obtain ⟨α⟩ := nonempty_ambientWeightedLeftDerivedIso.{u, v, a, t} K T S g hM hg hf
  obtain ⟨reflector⟩ := hAdj.nonempty_adjunction
  obtain ⟨ff⟩ := hR.ordinary
  let := ff.full
  let := ff.faithful
  let kP := ambientWeightedSourceLocalization.{u, max (u + 1) v t} K
  let kM := ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v t} hM
  let : kP.IsEquivalence := by dsimp [kP, ambientWeightedSourceLocalization]; infer_instance
  let : kM.IsEquivalence := by dsimp [kM, ambientWeightedTargetLocalization]; infer_instance
  let : (mapHomotopyCategory s).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hs
  let eP := kP.asEquivalence.symm.trans (mapHomotopyCategory s).asEquivalence
  let β : (qU).leftDerived ≅ (eP.functor ⋙ mapHomotopyCategory L) ⋙ kM :=
    (kP.asEquivalence.invFunIdAssoc _).symm ≪≫
      Functor.isoWhiskerLeft kP.asEquivalence.inverse
        (α ≪≫ Functor.isoWhiskerRight
          (θ ≪≫ IntervalCorrespondence.mapHomotopyCategoryCompIso s L) kM) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm kM
  let p := forgetEnrichmentLocalizationEquivalence (Pr (Index K))
  let m := forgetEnrichmentLocalizationEquivalence M
  let e := p.symm.trans eP
  let d := kM.asEquivalence.trans m
  let γ : (q).leftDerived ≅ (e.functor ⋙ mapHomotopyCategory L) ⋙ d.functor :=
    (p.invFunIdAssoc _).symm ≪≫
      Functor.isoWhiskerLeft p.inverse
        (weightedLeftDerivedForgetIso K T S g hM hg ≪≫ Functor.isoWhiskerRight β m.functor) ≪≫
      Functor.isoWhiskerLeft p.inverse (Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm d.functor
  exact ⟨isIso_counit_of_reflector_comparison (q).derivedAdjunction reflector e d γ,
    isIso_counit_of_reflector_comparison (qU).derivedAdjunction reflector eP kM.asEquivalence β⟩

include hAdj hR hGenerators in
/-- The weighted right derived functors are fully faithful under the same reflector
and coherent generator hypotheses. The second witness feeds the common localization. -/
theorem ambientWeightedDerivedRightFullyFaithful_of_presheafReflector :
    Nonempty (q).rightDerived.FullyFaithful ∧ Nonempty (qU).rightDerived.FullyFaithful := by
  obtain ⟨h, hU⟩ := ambientWeightedDerivedCounits_of_presheafReflector K T S g hM hg hBif
    hAdj hR hGenerators
  exact ⟨⟨(q).derivedAdjunction.fullyFaithfulROfIsIsoCounit⟩,
    ⟨(qU).derivedAdjunction.fullyFaithfulROfIsIsoCounit⟩⟩

end

end HigherToposTheory.ProjectiveYoneda
