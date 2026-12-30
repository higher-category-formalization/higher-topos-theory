module

public import HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramUncurrying
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams

/-!
# Bifibrant coefficients on the canonical projective index

The corrected whole-ambient form of HTT Proposition 4.2.4.4 on the
realization–singular presentation rectifies a small diagram on the
original bifibrant nerve. At a vertex the comparison evaluates the
actual enriched action, as in the ordinary-index comparison.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalCategory MonoidalClosed
  Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

open CombinatorialModelPresentability PresheafModels SplitUniverseQuillen
open EnrichedPresheafWeightedRealization
open StrictSimplicialDiagrams EnrichedModel EnrichedFunctorCategory
open ObjectPresentation (nerve)
open HigherToposTheory.ModelStructureChange (enrichedNerveMap)

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option hygiene false
set_option quotPrecheck false

local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment SSet.{u}
local notation "BN" => ObjectPresentation.nerve.{u, u + 1}

attribute [local instance] kanQuillenModelCategory

variable {D : Type (u + 1)} [Category.{u} D] [EnrichedOrdinaryCategory V D] [ModelCategory D]

local instance nativeCoefficientModel : ModelCategory (U D) := transportModelToForgetEnrichment D

private abbrev Whole (D : Type (u + 1)) [Category.{u} D] [ModelCategory D] :=
  (bifibrantObjects (⊤ : ObjectProperty D)).FullSubcategory

private def fromWhole : EnrichedFunctor V (Whole D) (BifibrantCategory D) where
  obj X := ⟨X.obj, (isCofibrant_forgetEnrichment_iff D _).2 X.property.2.1,
    (isFibrant_forgetEnrichment_iff D _).2 X.property.2.2⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private def toWhole : EnrichedFunctor V (BifibrantCategory D) (Whole D) where
  obj X := ⟨X.val, trivial, (isCofibrant_forgetEnrichment_iff D _).1 X.property.1,
    (isFibrant_forgetEnrichment_iff D _).1 X.property.2⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private def wholeNerveIso : enrichedNerve (Whole D) ≅ BN (BifibrantCategory D) where
  hom := enrichedNerveMap (fromWhole (D := D))
  inv := enrichedNerveMap (toWhole (D := D))
  hom_inv_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [enrichedNerveMap, EnrichedFunctor.comp, fromWhole, toWhole])
  inv_hom_id := by
    ext d σ
    exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
      simp [enrichedNerveMap, EnrichedFunctor.comp, fromWhole, toWhole])

variable {K : SSet.{u}}

private def attachBifibrancy (g : EnrichedFunctor V (realizationSingularCategory K) D)
    (h : ∀ x, bifibrantObjects (⊤ : ObjectProperty D) (g.obj x)) :
    EnrichedFunctor V (realizationSingularCategory K) (Whole D) where
  obj x := ⟨g.obj x, h x⟩
  map := g.map
  map_id := g.map_id
  map_comp := g.map_comp

-- The vertex calculation generalizes the ordinary-index restriction readback.
private theorem restrictionDiagram_eq
    {P : ObjectProperty (EnrichedFunctorCategory V (realizationSingularCategory K) D)}
    (h : ∀ (F : P.FullSubcategory) (x : realizationSingularCategory K),
      bifibrantObjects (⊤ : ObjectProperty D) (F.obj.toEnrichedFunctor.obj x))
    (p : (enrichedNerve P.FullSubcategory) _⦋0⦌) :
    (functionSpaceVertexEquiv _ _).symm
      ((restriction (realizationSingularCategory K) P (bifibrantObjects ⊤) h (presentation K)).app _ p) =
      (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
        liftedSimplicialNerveMap (attachBifibrancy _ (h (p.obj ⟨⟨0⟩⟩))) := by
  let C := realizationSingularCategory K
  change (functionSpaceVertexEquiv _ _).symm ((curry
    ((SSet.uliftFunctor.{u+1,u}).map
      (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ▷ enrichedNerve P.FullSubcategory ≫
        nerveEvaluation C P (bifibrantObjects ⊤) h)).app _ p) = _
  rw [curry_vertex]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro c
  let β := (coherentRealizationAdjunction.homEquiv _ _ (presentation K)).app n c.down
  let F := p.obj ⟨⟨0⟩⟩
  let θ := SimplexCategory.const n.unop ⦋0⦌ 0
  let α := (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp V p
  change evaluate C P (bifibrantObjects ⊤) h α β = β.comp V (attachBifibrancy _ (h F))
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  rw [evaluate_map_app]
  change compAt ((diagramEnrichedHomProjection F.obj.toEnrichedFunctor
      F.obj.toEnrichedFunctor (β.obj i)).app d ((α.map i j).app d t)) _ = _
  have he : (α.map i j).app d t = (eId V F).app d PUnit.unit := by
    let z : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
    change (p.map z z).app d _ = _
    have hconst := SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z)
      ((SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j)
      (CartesianMonoidalCategory.toUnit _ ≫ eId V z)
    exact (congrArg (fun a ↦ (p.map z z).app d a) (congr($(hconst).app d t))).trans
      (congr($(p.map_id z).app d PUnit.unit))
  rw [he]
  have hπ := congr($(diagram_eId_π F.obj (β.obj i)).app d PUnit.unit)
  change (diagramEnrichedHomProjection F.obj.toEnrichedFunctor F.obj.toEnrichedFunctor
      (β.obj i)).app d ((eId V F).app d PUnit.unit) =
    StrictSimplicialDiagrams.idAt d (F.obj.toEnrichedFunctor.obj (β.obj i)) at hπ
  rw [hπ]
  exact StrictSimplicialDiagrams.idAt_comp _

private theorem coefficient_after_wholeNerveIso
    (g : EnrichedFunctor V (realizationSingularCategory K) D)
    (h : ∀ x, bifibrantObjects (⊤ : ObjectProperty D) (g.obj x))
    (hg : ∀ x, Bifibrant D (g.obj x)) :
    ((SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
      liftedSimplicialNerveMap (attachBifibrancy g h)) ≫ (wholeNerveIso (D := D)).hom =
        projectiveYonedaCoefficientDiagram K g hg := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro c
  apply EnrichedFunctor.ext V (fun _ ↦ rfl)
  intro i j
  change (_ ≫ _) ≫ 𝟙 _ ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

/-- The ambient form of HTT 4.2.4.4 rectifies the prescribed coherent diagram
on the canonical realization–singular presentation in the original model. -/
theorem exists_bifibrantCoefficients_of_combinatorial
    (hD : IsSimplicialModelCategory.{u} D)
    (hComb : IsCombinatorialModelCategory.{u} D)
    (k : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ BN (BifibrantCategory D)) :
    let : (BN (BifibrantCategory D)).Quasicategory := by
      obtain ⟨T, hT⟩ := hD
      exact CombinatorialModelPresentability.bifibrantNerve_quasicategory D
        ⟨transportTensorCotensorToForgetEnrichment D T,
          transportTensorCotensorToForgetEnrichment_isModelCompatible D T hT⟩
    ∃ (g : EnrichedFunctor V (realizationSingularCategory K) D)
      (hg : ∀ x, Bifibrant D (g.obj x)),
      AreHomotopic (projectiveYonedaCoefficientDiagram K g hg) k := by
  let : (BN (BifibrantCategory D)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory D (forgetIsSimplicialModel hD)
  let : IsLocallyPresentable.{u} D := hComb.isLocallyPresentable
  let := kanQuillen_isMonoidalModelCategory.{u}
  obtain ⟨⟨R⟩, T, hT⟩ := (isEnrichedModelCategory_iff_exists (S := V)).1
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hD)
  obtain ⟨I, hSmallI, hC⟩ := hComb.exists_generatingCofibrations
  obtain ⟨J, hSmallJ, hTC⟩ := hComb.exists_generatingTrivialCofibrations
  let : IsSmall.{u} I := hSmallI
  let : IsSmall.{u} J := hSmallJ
  have hI : I.rlp = trivialFibrations D := by rw [← rlp_weakSaturation, ← hC, cofibrations_rlp]
  have hJ : J.rlp = fibrations D := by rw [← rlp_weakSaturation, ← hTC, trivialCofibrations_rlp]
  obtain ⟨B, _, hBC, hBW, _⟩ := JoyalBergner.exists_bergnerModelCategory_quillenEquivalence.{u}
  let : ModelCategory SmallSimplicialCategory.{u} := B
  let C := realizationSingularCategory K
  let M := projectiveModel C T R hT I J hI hJ
  let : ModelCategory (EnrichedFunctorCategory V C D) := M.model
  let e := wholeNerveIso (D := D)
  let q := projectiveBifibrantRestriction C T R M (⊤ : ObjectProperty D) (presentation K)
  have hq : SimplicialMap.IsCategoricalEquivalence q :=
    projectiveBifibrantRestriction_isCategoricalEquivalence_of_ambient
      C T R hT M I J hI hJ hBC hBW (presentation K)
      ((JoyalBergner.bergnerWeakEquivalences_iff _).2 (presentation_isGeometricEquivalence K))
  let c := q ≫ (ihom _).map e.hom
  have hc : SimplicialMap.IsCategoricalEquivalence c :=
    hq.comp (SimplicialMap.IsCategoricalEquivalence.of_isIso _)
  obtain ⟨a, ha⟩ := exists_diagram_representative hc k
  let F := a.obj ⟨⟨0⟩⟩
  let g := F.obj.toEnrichedFunctor
  have hF (F : (bifibrantDiagrams C (⊤ : ObjectProperty D)).FullSubcategory) (x : C) :
      bifibrantObjects (⊤ : ObjectProperty D) (F.obj.toEnrichedFunctor.obj x) :=
    ⟨trivial, ProjectiveModel.bifibrant_evaluation C T R M F.obj F.property.2.1 F.property.2.2 x⟩
  have hg (x : C) : Bifibrant D (g.obj x) := (fromWhole (D := D)).obj ⟨g.obj x, hF F x⟩ |>.property
  have hread :
      (functionSpaceVertexEquiv _ _).symm (c.app _ a) = projectiveYonedaCoefficientDiagram K g hg := by
    change (functionSpaceVertexEquiv _ _).symm (((ihom _).map e.hom).app _ (q.app _ a)) = _
    rw [← (functionSpaceVertexEquiv _ _).apply_symm_apply (q.app _ a), functionSpaceVertexEquiv_post,
      Equiv.symm_apply_apply]
    change (functionSpaceVertexEquiv _ _).symm
      ((restriction C _ _ hF (presentation K)).app _ a) ≫ e.hom = _
    rw [restrictionDiagram_eq hF a]
    exact coefficient_after_wholeNerveIso g (hF F) hg
  rw [hread] at ha
  exact ⟨g, hg, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha⟩

section CommonChoice

local notation "Idx" => realizationSingularCategory
local notation "Pr" => EnrichedPresheaf V

variable {M N : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{u} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance nativeFirstTargetModel : ModelCategory (U M) := transportModelToForgetEnrichment M
local instance nativeSecondTargetModel : ModelCategory (U N) := transportModelToForgetEnrichment N
local instance nativeProjectivePresheafModel (K : SSet.{u}) : ModelCategory (Pr (Idx K)) :=
  (strictPresheafModel (Idx K)).model
local instance nativeProjectiveUnderlyingModel (K : SSet.{u}) : ModelCategory (U (Pr (Idx K))) :=
  transportModelToForgetEnrichment (Pr (Idx K))

/-- The reflector of the first native bifibrant nerve supplies a common small
site. Rectification in the two original models gives the bifibrant coefficient
diagrams there. The first original weighted derived counit is invertible. -/
theorem exists_commonBifibrantCoefficients
    (T : EnrichedTensors V M) (S : EnrichedCotensors V M)
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    (e : BN (BifibrantCategory M) ⟶ BN (BifibrantCategory N)) :
    let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
    ∃ (K : SSet.{u}) (_ : K.Quasicategory)
      (gM : EnrichedFunctor V (Idx K) M) (gN : EnrichedFunctor V (Idx K) N)
      (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x))
      (hCofM : ∀ x, IsCofibrant (gM.obj x)),
      IsIso (realizationQuillenOnForgetEnrichment K T S gM hM hCofM).derivedAdjunction.counit ∧
      functionSpaceIsoClass (projectiveYonedaCoefficientDiagram K gM hBifM ≫ e) =
        functionSpaceIsoClass (projectiveYonedaCoefficientDiagram K gN hBifN) := by
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : (BN (BifibrantCategory M)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM)
  let : (BN (BifibrantCategory N)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN)
  have hP := isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial M
    (isCombinatorialModelCategory_forgetEnrichment M hCombM) (forgetIsSimplicialModel hM)
  obtain ⟨K, hK, L, R, hLR, hR, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hP
  obtain ⟨gM, hBifM, hMgen⟩ := exists_bifibrantCoefficients_of_combinatorial
    hM hCombM (printedYonedaEmbedding K ≫ L)
  obtain ⟨gN, hBifN, hNgen⟩ := exists_bifibrantCoefficients_of_combinatorial
    hN hCombN ((printedYonedaEmbedding K ≫ L) ≫ e)
  have hCofM (x) : IsCofibrant (gM.obj x) :=
    (isCofibrant_forgetEnrichment_iff M _).1 (hBifM x).1
  exact ⟨K, hK, gM, gN, hBifM, hBifN, hCofM,
    weightedDerivedCounit_of_presheafReflector K T S gM hM hCofM hBifM hP hLR hR hMgen,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 ((hMgen.comp_right e).trans hNgen.symm)⟩

/-- The native-size comparison toward [HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930).
The original bifibrant nerve equivalence determines a common small index and
a simplicial left Bousfield localization of its projective presheaf model.
The two weighted adjunctions are Quillen equivalences from this model, and
their localized left derived functors compare under the equivalence induced
by the specified nerve map. -/
theorem exists_commonWeightedLocalization_of_nativeEquivalence
    (TM : EnrichedTensors V M) (SM : EnrichedCotensors V M)
    (TN : EnrichedTensors V N) (SN : EnrichedCotensors V N)
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {e : BN (BifibrantCategory M) ⟶ BN (BifibrantCategory N)} (he : categoricalEquivalences e) :
    let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
    let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
    ∃ (K : SSet.{u}) (_ : K.Quasicategory)
      (gM : EnrichedFunctor V (Idx K) M) (gN : EnrichedFunctor V (Idx K) N)
      (hCofM : ∀ x, IsCofibrant (gM.obj x)) (hCofN : ∀ x, IsCofibrant (gN.obj x))
      (loc : LeftBousfieldLocalization (U (Pr (Idx K)))),
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TM SM gM hM hCofM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model =
        (realizationQuillenOnForgetEnrichment K TN SN gN hN hCofN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (Idx K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (Idx K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (Idx K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ (weightedTargetHomotopyEquivalence hM hN he).functor ≅
             jN.leftDerived)) := by
  let : IsLocallyPresentable.{u} M := hCombM.isLocallyPresentable
  let : IsLocallyPresentable.{u} N := hCombN.isLocallyPresentable
  obtain ⟨K, hK, gM, gN, hBifM, hBifN, hCofM, hCounit, hGenClass⟩ :=
    exists_commonBifibrantCoefficients TM SM hM hN hCombM hCombN e
  have hCofN (x) : IsCofibrant (gN.obj x) :=
    (isCofibrant_forgetEnrichment_iff N _).1 (hBifN x).1
  let qM := realizationQuillenOnForgetEnrichment K TM SM gM hM hCofM
  let : IsIso qM.derivedAdjunction.counit := hCounit
  let ff := qM.derivedAdjunction.fullyFaithfulROfIsIsoCounit
  let : (BN (BifibrantCategory N)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN)
  have hGen := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hGenClass
  have hPresN := isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial N
    (isCombinatorialModelCategory_forgetEnrichment N hCombN) (forgetIsSimplicialModel hN)
  obtain ⟨loc, hW₁, hW₂, hComb, hSimp, hProper, hEquivalences⟩ :=
    exists_commonWeightedLocalization_of_generators K TM SM gM hM hCofM TN SN gN hN hCofN
      hCombM hBifM hBifN hPresN he hGen ff.full ff.faithful
  exact ⟨K, hK, gM, gN, hCofM, hCofN, loc, hW₁, hW₂, hComb, hSimp, hProper, hEquivalences⟩

end CommonChoice

end
end HigherToposTheory.ProjectiveYoneda
