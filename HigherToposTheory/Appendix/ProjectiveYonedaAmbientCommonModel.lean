module

public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientCommonGenerators
public import HigherToposTheory.Appendix.ProjectiveYonedaAmbientDerivedCounit
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# A common ambient model from a supplied presheaf reflector

For the converse of HTT Remark A.3.7.7, a presheaf reflector on a fixed
small site supplies both coefficient diagrams and the first derived right
adjoint's full faithfulness. The resulting common localization uses the
original projective model at the site's smallness bound.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits SSet
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.PresheafPresentabilityUniversal (admitsSmallColimits_ambientPresheaves)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v w a b

set_option backward.isDefEq.respectTransparency false
set_option hygiene false

attribute [local instance] kanQuillenModelCategory

local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment SSet.{u}
local notation "Index" => realizationSingularCategory
local notation "Pr" => EnrichedPresheaf SSet.{u}
local notation "X" => (SSet.uliftFunctor.{max (u + 1) v w, max u v}).obj
  (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))
local notation "Y" => (SSet.uliftFunctor.{max (u + 1) v w, max u w}).obj
  (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))
local notation "P" => PresheafAmbient.presheaves.{u, max (u + 1) v w} K
local notation "j" => PresheafAmbient.yoneda.{u, max (u + 1) v w} K

variable (K : SSet.{u}) {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance : ModelCategory (Pr (Index K)) := (strictPresheafModel (Index K)).model
local instance : ModelCategory (U (Pr (Index K))) :=
  transportModelToForgetEnrichment (Pr (Index K))
local instance : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance : ModelCategory (U N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

set_option maxHeartbeats 1800000 in
/-- The supplied reflector and target equivalence determine two coherent bifibrant
coefficient functors on the same original small site. Their weighted adjunctions
are Quillen equivalences out of one simplicial left Bousfield localization, and
their localized realizations compare under the given target equivalence. -/
theorem exists_ambientCommonWeightedLocalization_of_presheafReflector
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {L : P ⟶ X} {R : X ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L R)
    (hR : SimplicialMap.IsFullyFaithful R) {e : X ⟶ Y} (he : categoricalEquivalences e) :
    letI : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
    letI : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
    ∃ (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M)
      (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N)
      (gM : EnrichedFunctor V (Index K) M) (gN : EnrichedFunctor V (Index K) N)
      (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x))
      (hCofM : ∀ x, IsCofibrant (gM.obj x)) (hCofN : ∀ x, IsCofibrant (gN.obj x))
      (loc : LeftBousfieldLocalization (U (Pr (Index K)))),
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM) (j ≫ L) ∧
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM ≫ e)
        (ambientWeightedCoefficientDiagram.{u, w, b, v} K gN hBifN) ∧
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TM SM gM hM hCofM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TN SN gN hN hCofN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Index K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
             jN.leftDerived)) := by
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  let : (X).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  let : (Y).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  have hColimitsM : PresheafAmbient.AdmitsSmallColimits.{u} X :=
    hAdj.admitsSmallColimits hR (admitsSmallColimits_ambientPresheaves.{u, max (u + 1) v w} K)
  have hColimitsN : PresheafAmbient.AdmitsSmallColimits.{u} Y :=
    admitsSmallColimits_of_categoricalEquivalences he hColimitsM
  obtain ⟨gM, gN, hBifM, hBifN, hCofM, hCofN, hGenM, hCoeff⟩ :=
    exists_commonAmbientBifibrantCoefficients_of_reflector.{u, v, a, w, b, 0}
      hM hN hCombM hCombN L e
  let := kanQuillen_isMonoidalModelCategory.{u}
  obtain ⟨⟨TM⟩, ⟨SM⟩, _⟩ := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hM
  obtain ⟨⟨TN⟩, ⟨SN⟩, _⟩ := isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hN
  obtain ⟨_, ⟨ff⟩⟩ :=
    ambientWeightedDerivedRightFullyFaithful_of_presheafReflector.{u, v, a, w}
      K TM SM gM hM hCofM hBifM hAdj hR hGenM
  obtain ⟨loc, hWM, hWN, hComb, hSimp, hProper, hQuillen⟩ :=
    exists_ambientCommonWeightedLocalization K TM SM gM hM hCofM TN SN gN hN hCofN
      hCombM hBifM hBifN he hColimitsN hCoeff ff.full ff.faithful
  exact ⟨TM, SM, TN, SN, gM, gN, hBifM, hBifN, hCofM, hCofN, loc, hGenM, hCoeff,
    hWM, hWN, hComb, hSimp, hProper, hQuillen⟩

set_option maxHeartbeats 1200000 in
/-- Two original combinatorial simplicial model categories with equivalent ambient
bifibrant nerves have a common small weighted presentation. The source is a
simplicial left Bousfield localization of the projective presheaf model at the
original smallness bound. The two localized weighted Quillen equivalences induce
isomorphic realizations under the equivalence specified by the given nerve map. -/
theorem exists_ambientCommonWeightedLocalization_of_equivalence
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {e : X ⟶ Y} (he : categoricalEquivalences e) :
    letI : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
    letI : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
    ∃ (K : SSet.{u}) (_ : K.Quasicategory)
      (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M)
      (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N)
      (gM : EnrichedFunctor V (Index K) M) (gN : EnrichedFunctor V (Index K) N)
      (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x))
      (hCofM : ∀ x, IsCofibrant (gM.obj x)) (hCofN : ∀ x, IsCofibrant (gN.obj x))
      (loc : LeftBousfieldLocalization (U (Pr (Index K)))),
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM ≫ e)
        (ambientWeightedCoefficientDiagram.{u, w, b, v} K gN hBifN) ∧
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TM SM gM hM hCofM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TN SN gN hN hCofN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Index K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Index K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
             jN.leftDerived)) := by
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  obtain ⟨K, hK, L, R, hAdj, hR⟩ :=
    hasPresheafLocalization_ambientBifibrantNerve.{u, v, a, w} hM hCombM
  obtain ⟨TM, SM, TN, SN, gM, gN, hBifM, hBifN, hCofM, hCofN, loc, _, hCoeff, hWM, hWN,
    hComb, hSimp, hProper, hQuillen⟩ :=
    exists_ambientCommonWeightedLocalization_of_presheafReflector K hM hN hCombM hCombN hAdj hR he
  exact ⟨K, hK, TM, SM, TN, SN, gM, gN, hBifM, hBifN, hCofM, hCofN, loc, hCoeff, hWM, hWN,
    hComb, hSimp, hProper, hQuillen⟩

end

end HigherToposTheory.ProjectiveYoneda
