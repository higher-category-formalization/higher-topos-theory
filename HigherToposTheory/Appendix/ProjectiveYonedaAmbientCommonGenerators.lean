module

public import HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import all HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter4.DiagramExistenceTransport
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.StrictEnrichedSupportedChunkCover
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
public import HigherToposTheory.Chapter5.PresheafLocalizationLimits
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramUncurrying
import all HigherToposTheory.Chapter1.StrictSimplicialDiagrams
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Bifibrant coefficients in a common ambient universe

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

universe u v a w b t

set_option backward.isDefEq.respectTransparency false
set_option hygiene false
set_option quotPrecheck false

local notation "V" => SSet.{u}
local notation "U" => ForgetEnrichment SSet.{u}
local notation "BN" => ObjectPresentation.nerve.{u, v}

attribute [local instance] kanQuillenModelCategory

variable {D : Type v} [Category.{a} D] [EnrichedOrdinaryCategory V D] [ModelCategory D]

local instance ambientChoiceForgetModel : ModelCategory (U D) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment D

private theorem coefficientBifibrant_iff (X : D) : Bifibrant D X ↔ IsCofibrant X ∧ IsFibrant X :=
  and_congr
    (isCofibrant_iff_of_equivalence (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv D)
      (fun _ _ _ ↦ Iff.rfl) (ForgetEnrichment.of V X))
    (isFibrant_iff_of_equivalence (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv D)
      (fun _ _ _ ↦ Iff.rfl) (ForgetEnrichment.of V X))

private abbrev Whole (D : Type v) [Category.{a} D] [ModelCategory D] :=
  (bifibrantObjects (⊤ : ObjectProperty D)).FullSubcategory

private def fromWhole : EnrichedFunctor V (Whole D) (BifibrantCategory D) where
  obj X := ⟨X.obj, (coefficientBifibrant_iff X.obj).2 X.property.2⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]

private def toWhole : EnrichedFunctor V (BifibrantCategory D) (Whole D) where
  obj X := ⟨X.val, trivial, (coefficientBifibrant_iff X.val).1 X.property⟩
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

-- Keep the target's original object universe when the enriching universe is larger.
private def smallToOriginalNerveMap {B : SmallSimplicialCategory.{u}} {A : Type v}
    [EnrichedCategory V A] (G : EnrichedFunctor V B A) :
    (SSet.uliftFunctor.{v, u}).obj (simplicialNerveFunctor.obj B) ⟶ BN A where
  app _ := ↾fun s ↦ s.down.comp V G
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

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
      (SSet.uliftFunctor.{v, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
        smallToOriginalNerveMap (attachBifibrancy _ (h (p.obj ⟨⟨0⟩⟩))) := by
  let C := realizationSingularCategory K
  change (functionSpaceVertexEquiv _ _).symm ((curry
    ((SSet.uliftFunctor.{v,u}).map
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

private def originalCoefficientDiagram (g : EnrichedFunctor V (realizationSingularCategory K) D)
    (hg : ∀ x, Bifibrant D (g.obj x)) :
    (SSet.uliftFunctor.{v, u}).obj K ⟶ BN (BifibrantCategory D) :=
  (SSet.uliftFunctor.{v, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
    smallToOriginalNerveMap (liftedCoefficient K g hg)

private theorem coefficient_after_wholeNerveIso
    (g : EnrichedFunctor V (realizationSingularCategory K) D)
    (h : ∀ x, bifibrantObjects (⊤ : ObjectProperty D) (g.obj x))
    (hg : ∀ x, Bifibrant D (g.obj x)) :
    ((SSet.uliftFunctor.{v, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
      smallToOriginalNerveMap (attachBifibrancy g h)) ≫ (wholeNerveIso (D := D)).hom =
        originalCoefficientDiagram g hg := by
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
private theorem exists_originalBifibrantCoefficients
    (hD : IsSimplicialModelCategory.{u} D)
    (hComb : IsCombinatorialModelCategory.{u} D)
    (k : (SSet.uliftFunctor.{v, u}).obj K ⟶ BN (BifibrantCategory D)) :
    let : (BN (BifibrantCategory D)).Quasicategory :=
      CombinatorialModelPresentability.bifibrantNerve_quasicategory D (forgetIsSimplicialModel hD)
    ∃ (g : EnrichedFunctor V (realizationSingularCategory K) D)
      (hg : ∀ x, Bifibrant D (g.obj x)),
      AreHomotopic (originalCoefficientDiagram g hg) k := by
  let : (BN (BifibrantCategory D)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory D (forgetIsSimplicialModel hD)
  let : IsLocallyPresentable.{u} D := hComb.isLocallyPresentable
  let : LocallySmall.{u} D := ⟨fun X Y ↦ small_of_injective (eHomEquiv V (C := D) (X := X) (Y := Y)).injective⟩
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
      (functionSpaceVertexEquiv _ _).symm (c.app _ a) = originalCoefficientDiagram g hg := by
    change (functionSpaceVertexEquiv _ _).symm (((ihom _).map e.hom).app _ (q.app _ a)) = _
    rw [← (functionSpaceVertexEquiv _ _).apply_symm_apply (q.app _ a), functionSpaceVertexEquiv_post,
      Equiv.symm_apply_apply]
    change (functionSpaceVertexEquiv _ _).symm
      ((restriction C _ _ hF (presentation K)).app _ a) ≫ e.hom = _
    rw [restrictionDiagram_eq hF a]
    exact coefficient_after_wholeNerveIso g (hF F) hg
  rw [hread] at ha
  exact ⟨g, hg, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 ha⟩


local notation "Lift" => SSet.uliftFunctor.{max (u + 1) v t, max u v}
local notation "IndexLift" => SSet.uliftFunctor.{max (u + 1) v t, u + 1}

private def coefficientIndexIso (K : SSet.{u}) :
    (IndexLift).obj ((SSet.uliftFunctor.{u + 1, u}).obj K) ≅
      (Lift).obj ((SSet.uliftFunctor.{v, u}).obj K) :=
  (weightedLiftIso.{u, u + 1, max (u + 1) v t} K).symm ≪≫
    weightedLiftIso.{u, v, max (u + 1) v t} K

private theorem ambientCoefficient_eq (g : EnrichedFunctor V (realizationSingularCategory K) D)
    (hg : ∀ x, Bifibrant D (g.obj x)) :
    ambientWeightedCoefficientDiagram.{u, v, a, t} K g hg =
      (coefficientIndexIso.{u, v, t} K).hom ≫ (Lift).map (originalCoefficientDiagram g hg) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  rfl

/-- A diagram of the original small shape in the lifted bifibrant nerve is represented
by an actual bifibrant enriched coefficient functor in the original model. -/
theorem exists_ambientBifibrantCoefficients_of_combinatorial
    (hD : IsSimplicialModelCategory.{u} D)
    (hComb : IsCombinatorialModelCategory.{u} D)
    (k : (IndexLift).obj ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
      (Lift).obj (BN (BifibrantCategory D))) :
    ∃ (g : EnrichedFunctor V (realizationSingularCategory K) D)
      (hg : ∀ x, Bifibrant D (g.obj x)),
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, t} K g hg) k := by
  let : (BN (BifibrantCategory D)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory D (forgetIsSimplicialModel hD)
  let : ((Lift).obj (BN (BifibrantCategory D))).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let i := coefficientIndexIso.{u, v, t} K
  let ff := fullyFaithfulSSetULift.{max u v, max (u + 1) v t}
  let l := ff.preimage (i.inv ≫ k)
  have hl : i.hom ≫ (Lift).map l = k := by
    rw [show (Lift).map l = i.inv ≫ k from ff.map_preimage _, Iso.hom_inv_id_assoc]
  obtain ⟨g, hg, h⟩ := exists_originalBifibrantCoefficients hD hComb l
  refine ⟨g, hg, ?_⟩
  rw [ambientCoefficient_eq, ← hl]
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_ulift_eq.{max u v, max (u + 1) v t}
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)) |>.comp_left i.hom

set_option maxHeartbeats 1000000 in
/-- The ambient bifibrant nerve of the original model has a reflective presheaf
presentation at the original smallness bound. The simplicial Dugger equivalence gives
a native-sized comparison model, whose presheaf reflector lifts to the ambient nerve. -/
theorem hasPresheafLocalization_ambientBifibrantNerve
    (hD : IsSimplicialModelCategory.{u} D) (hComb : IsCombinatorialModelCategory.{u} D) :
    HasPresheafLocalization.{u, max (u + 1) v t} ((Lift).obj (BN (BifibrantCategory D))) := by
  let hDU := forgetIsSimplicialModel hD
  obtain ⟨C, hC, loc, hCombLoc, hSimpLoc, -, f, hf⟩ :=
    exists_simplicialDuggerEquivalence_of_combinatorialSimplicial D
      (ForgetEnrichmentModelTransport.isCombinatorialModelCategory_forgetEnrichment D hComb) hDU
  let : SmallCategory C := hC
  let : EnrichedOrdinaryCategory V (Cᵒᵖ ⥤ SSet.{u}) :=
    WeakExponentialLimit.Dugger.projectivePresheafEnrichedOrdinaryCategory Cᵒᵖ
  let : ModelCategory (Cᵒᵖ ⥤ SSet.{u}) := projectiveKanQuillenModelCategory Cᵒᵖ
  let : ModelCategory (U (Cᵒᵖ ⥤ SSet.{u})) := transportModelToForgetEnrichment (Cᵒᵖ ⥤ SSet.{u})
  let B := ModelStructureChange.WithModel (Cᵒᵖ ⥤ SSet.{u}) loc.model
  let Y := ObjectPresentation.nerve.{u, u + 1} (BifibrantCategory B)
  let Z := BN (BifibrantCategory D)
  let : Y.Quasicategory := CombinatorialModelPresentability.bifibrantNerve_quasicategory B hSimpLoc
  let : Z.Quasicategory := CombinatorialModelPresentability.bifibrantNerve_quasicategory D hDU
  have hY : IsPresentableQuasicategory.{u, u + 1} Y :=
    isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial B hCombLoc hSimpLoc
  obtain ⟨K, hK, l, r, hAdj, hR, -⟩ := ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hY
  let E := SSet.uliftFunctor.{t, max (u + 1) v}
  let left := weightedLiftIso.{u + 1, max (u + 1) v, t} Y
  let right := weightedLiftIso.{max u v, max (u + 1) v, t} Z
  let F : (IndexLift).obj Y ⟶ (Lift).obj Z := left.hom ≫ E.map f ≫ right.inv
  have hF : categoricalEquivalences F := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso left.hom)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hf)
      (categoricalEquivalences.of_isIso right.inv))
  let : (printedPresheaves K).Quasicategory := presheaves.quasicategory K
  let : ((IndexLift).obj (printedPresheaves K)).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((IndexLift).obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : ((Lift).obj Z).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨G, hG, hFG, -⟩ := categoricalEquivalences.exists_inverse_adjunctions hF
  exact ⟨K, hK, (IndexLift).map l ≫ F, G ≫ (IndexLift).map r,
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj.uliftFunctor_map hFG,
    SimplicialMap.IsFullyFaithful.comp_of_quasicategories (categoricalEquivalences.fullyFaithful hG)
      ((isFullyFaithful_ulift_iff r).2 hR)⟩


section CommonChoice

variable {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory V N] [ModelCategory N]

local instance ambientChoiceFirstForgetModel : ModelCategory (U M) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance ambientChoiceSecondForgetModel : ModelCategory (U N) :=
  ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

local notation "XM" => (SSet.uliftFunctor.{max (u + 1) v w t, max u v}).obj
  (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))
local notation "XN" => (SSet.uliftFunctor.{max (u + 1) v w t, max u w}).obj
  (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))
local notation "P" => PresheafAmbient.presheaves.{u, max (u + 1) v w t}
local notation "j" => PresheafAmbient.yoneda.{u, max (u + 1) v w t}

/-- A chosen ambient reflector supplies the same small generator shape in both original
models. Restriction to the generators and transport of that restriction use the actual
reflector and the supplied map of ambient bifibrant nerves. -/
theorem exists_commonAmbientBifibrantCoefficients_of_reflector
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    {K : SSet.{u}} (L : (P) K ⟶ XM) (e : XM ⟶ XN) :
    ∃ (gM : EnrichedFunctor V (realizationSingularCategory K) M)
      (gN : EnrichedFunctor V (realizationSingularCategory K) N)
      (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x)),
      (∀ x, IsCofibrant (gM.obj x)) ∧ (∀ x, IsCofibrant (gN.obj x)) ∧
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, max w t} K gM hBifM) ((j) K ≫ L) ∧
      AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, max w t} K gM hBifM ≫ e)
        (ambientWeightedCoefficientDiagram.{u, w, b, max v t} K gN hBifN) := by
  let : (XM).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  let : (XN).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  obtain ⟨gM, hBifM, hMgen⟩ := exists_ambientBifibrantCoefficients_of_combinatorial.{u, v, a, max w t}
    hM hCombM ((j) K ≫ L)
  obtain ⟨gN, hBifN, hNgen⟩ := exists_ambientBifibrantCoefficients_of_combinatorial.{u, w, b, max v t}
    hN hCombN (((j) K ≫ L) ≫ e)
  exact ⟨gM, gN, hBifM, hBifN,
    fun x ↦ ((coefficientBifibrant_iff (gM.obj x)).1 (hBifM x)).1,
    fun x ↦ ((coefficientBifibrant_iff (gN.obj x)).1 (hBifN x)).1,
    hMgen, (hMgen.comp_right e).trans hNgen.symm⟩

/-- A reflective presentation at the original smallness bound gives a common small
index and bifibrant enriched coefficients in both original models. The returned adjunction
is the actual ambient reflector used to choose the first coefficient diagram. The second
ambient nerve has colimits at the same smallness bound via the supplied equivalence. -/
theorem exists_commonAmbientBifibrantCoefficients
    (hM : IsSimplicialModelCategory.{u} M) (hN : IsSimplicialModelCategory.{u} N)
    (hCombM : IsCombinatorialModelCategory.{u} M) (hCombN : IsCombinatorialModelCategory.{u} N)
    (hReflector : HasPresheafLocalization.{u, max (u + 1) v w t} XM)
    {e : XM ⟶ XN} (he : categoricalEquivalences e) :
    PresheafAmbient.AdmitsSmallColimits.{u} XN ∧
    ∃ (K : SSet.{u}) (_ : K.Quasicategory)
      (L : (P) K ⟶ XM) (R : XM ⟶ (P) K),
      IsQuasicategoryLeftAdjoint L R ∧ SimplicialMap.IsFullyFaithful R ∧
      ∃ (gM : EnrichedFunctor V (realizationSingularCategory K) M)
        (gN : EnrichedFunctor V (realizationSingularCategory K) N)
        (hBifM : ∀ x, Bifibrant M (gM.obj x)) (hBifN : ∀ x, Bifibrant N (gN.obj x)),
        (∀ x, IsCofibrant (gM.obj x)) ∧ (∀ x, IsCofibrant (gN.obj x)) ∧
        AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, max w t} K gM hBifM) ((j) K ≫ L) ∧
        AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, max w t} K gM hBifM ≫ e)
          (ambientWeightedCoefficientDiagram.{u, w, b, max v t} K gN hBifN) := by
  obtain ⟨K, hK, L, R, hAdj, hR⟩ := hReflector
  let : (XM).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  let : (XN).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  let : ((P) K).Quasicategory := (quasicategory_ulift_iff _).2 (presheaves.quasicategory K)
  have hColimits : PresheafAmbient.AdmitsSmallColimits.{u} XM :=
    hAdj.admitsSmallColimits hR
      (PresheafPresentabilityUniversal.admitsSmallColimits_ambientPresheaves.{u, max (u + 1) v w t} K)
  refine ⟨admitsSmallColimits_of_categoricalEquivalences he hColimits, K, hK, L, R, hAdj, hR, ?_⟩
  exact exists_commonAmbientBifibrantCoefficients_of_reflector hM hN hCombM hCombN L e

end CommonChoice

end
end HigherToposTheory.ProjectiveYoneda
