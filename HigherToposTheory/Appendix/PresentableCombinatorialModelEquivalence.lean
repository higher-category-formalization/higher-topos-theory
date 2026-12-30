module

public import HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete
import all HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete
public import HigherToposTheory.Chapter5.PresheafStrictificationModel
import HigherToposTheory.Chapter5.PresheafDiagramComparison
public import HigherToposTheory.Chapter4.KanEvaluationClasses
import HigherToposTheory.Chapter1.AllCofibrantLeftProper
import HigherToposTheory.Chapter1.EnrichedTensorConicalLimits
import HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
import HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion

/-!
# Unconditional equivalence between presentable ∞-categories and combinatorial simplicial model categories

Proves the full unconditional equivalence of
[HTT Proposition A.3.7.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=929),
April 9, 2017, printed pp. 911–912 (PDF pp. 929–930):

> *Let `𝒞` be an ∞-category. The following conditions are equivalent:*
> *(1) The ∞-category `𝒞` is presentable.*
> *(2) There exists a combinatorial simplicial model category `𝐀` and an equivalence
>      `𝒞 ≃ N(𝐀°)`.*

## Architecture & Attribution

This module completes the partial formalization from Hub `#3937` (PR `#1984`,
`HigherToposTheory/Chapter5/CombinatorialModelPresentabilityComplete.lean`), which established
unconditional `(2) ⇒ (1)` for every combinatorial simplicial model category `𝐀` and reduced
`(1) ⇒ (2)` to presenting `printedPresheaves K` as the bifibrant coherent nerve of a left proper
combinatorial simplicial model category for an arbitrary small quasicategory `K`.

With HTT Proposition 5.1.1.1 now mounted unconditionally in
`HigherToposTheory/Chapter5/PresheafStrictificationModel.lean` and
`HigherToposTheory/Chapter5/PresheafDiagramComparison.lean`, we discharge that remaining step:

1. **Strict projective presheaf model structure**
   (`strictPresheafModel_isCombinatorial_leftProper_simplicial`): for every small simplicial
   category `B`, the strict enriched diagram category
   `EnrichedFunctorCategory SSet.{u} (O B) SSet.{u}` endowed with
   `(PresheafModels.strictPresheafModel B).model` is combinatorial (`KanEvaluationClasses.diagram_isCombinatorial_kan`),
   simplicial (`isEnrichedModelCategory_iff_isSimplicialModelCategory`), and left proper
   (componentwise pushouts via `EnrichedCotensors.evaluation_preservesColimitsOfShape` plus
   `isLeftProper_of_all_cofibrant` on Kan–Quillen `SSet.{u}`).
2. **Nerve identification & HTT 5.1.1.1 presentation**
   (`strictPresheafBifibrantNerveIso`,
   `exists_categoricalEquivalence_strictPresheafBifibrantNerve_printedPresheaves`): for any small
   simplicial set `K : SSet.{u}`, taking `B = coherentRealization.obj K` and `φ = 𝟙 B` in
   `PresheafModels.presheafStrictificationMap_isCategoricalEquivalence` yields a categorical
   equivalence `nerve (BifibrantCategory (EnrichedFunctorCategory SSet.{u} (O B) SSet.{u})) ⟶
   printedPresheaves K`.
3. **Unconditional `(1) ⇒ (2)` and full `(1) ⇔ (2)`**
   (`exists_leftProperCombinatorialSimplicialModel_of_isPresentable`,
   `exists_combinatorialSimplicialModel_of_isPresentable`,
   `isPresentable_iff_exists_combinatorialSimplicialModel`,
   `isPresentableQuasicategory_iff_exists_combinatorialSimplicialModel`): combining HTT 5.5.1.1,
   HTT 5.5.4.2(3), and left Bousfield localization existence (HTT A.3.7.3–A.3.7.4) with the
   mounted unconditional `(2) ⇒ (1)` proves the complete equivalence under both literal
   HTT Definitions 5.4.2.1 / 5.5.0.1 (`IsIndAccessible ∧ AdmitsSmallColimits`) and
   `IsPresentableQuasicategory`.

All declarations live under `HigherToposTheory.CombinatorialModelPresentability` with no global
instances.
-/

public section

open CategoryTheory hiding nerve
open EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalCategory
  MonoidalClosed MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.SplitUniverseQuillen.ObjectPresentation
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedModel
open scoped Simplicial SimplicialSelfEnrichment

noncomputable section

universe u

namespace HigherToposTheory.CombinatorialModelPresentability

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}

/-! ### Section 1: Strict projective simplicial presheaves as a left proper combinatorial simplicial model category -/

section StrictPresheafModelProperties

attribute [local instance] kanQuillenModelCategory

/-- The strict projective diagram model `(strictPresheafModel B).model` satisfies
`EnrichedModel.IsProjectiveModel` over `NativeCoherentOpposite.O B`. -/
theorem strictPresheafModel_isProjectiveModel (B : SmallSimplicialCategory.{u}) :
    letI := (strictPresheafModel B).model
    IsProjectiveModel SSet.{u} (NativeCoherentOpposite.O B) SSet.{u} := by
  let := (strictPresheafModel B).model
  refine ⟨?_, (strictPresheafModel B).weakEquivalences_eq, (strictPresheafModel B).fibrations_eq⟩
  rw [← trivialFibrations_llp]
  change (fibrations _ ⊓ weakEquivalences _).llp = _
  rw [(strictPresheafModel B).fibrations_eq, (strictPresheafModel B).weakEquivalences_eq]
  rfl

/-- Kan–Quillen `SSet.{u}` is left proper since every simplicial set is cofibrant. -/
private theorem kanQuillen_isLeftProper : IsLeftProper SSet.{u} :=
  isLeftProper_of_all_cofibrant SSet.{u} fun X ↦
    (isCofibrant_iff X).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- For every small simplicial category `B`, the strict projective model structure
`(strictPresheafModel B).model` on
`EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}` is
combinatorial, left proper, and simplicial. -/
theorem strictPresheafModel_isCombinatorial_leftProper_simplicial
    (B : SmallSimplicialCategory.{u}) :
    letI := (strictPresheafModel B).model
    IsCombinatorialModelCategory.{u}
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) ∧
      IsLeftProper
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) ∧
      IsSimplicialModelCategory.{u}
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) := by
  let := (strictPresheafModel B).model
  have : IsMonoidalModelCategory SSet.{u} := kanQuillen_isMonoidalModelCategory.{u}
  have hCombSSet : IsCombinatorialModelCategory.{u} SSet.{u} :=
    SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory.{u}
  have hEnrSSet : IsEnrichedModelCategory SSet.{u} SSet.{u} := isEnrichedModelCategory_self
  have hProj : IsProjectiveModel SSet.{u} (NativeCoherentOpposite.O B) SSet.{u} :=
    strictPresheafModel_isProjectiveModel B
  obtain ⟨hComb, hEnr⟩ :=
    diagram_isCombinatorial_kan (NativeCoherentOpposite.O B) hCombSSet hEnrSSet hProj
  have hSimp : IsSimplicialModelCategory.{u}
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) :=
    isEnrichedModelCategory_iff_isSimplicialModelCategory.1 hEnr
  -- Left properness: pushouts are computed pointwise and projective cofibrations are pointwise
  -- Kan–Quillen cofibrations.
  have hCofLe : cofibrations
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) ≤
      EnrichedFunctorCategory.injectiveCofibrations := by
    obtain ⟨T⟩ := hEnrSSet.tensored
    obtain ⟨R⟩ := hEnrSSet.cotensored
    have hT : T.IsModelCompatible := (T.isLeftQuillenBifunctor_iff R).1 (hEnrSSet.tensor T)
    have := hCombSSet.isLocallyPresentable
    obtain ⟨I, hIs, hI⟩ := hCombSSet.exists_generatingCofibrations
    have hIr : I.rlp = trivialFibrations SSet.{u} := by
      rw [← rlp_weakSaturation.{u}, ← hI, cofibrations_rlp]
    rw [hProj.cofibrations_eq]
    exact (EnrichedFunctorCategory.enrichedDiagramCofibrationGeneration T R
      isExcellentModelCategory_kan.allCofibrant hT _ hProj.cofibrations_eq I hIr).2.1
  have hLP : IsLeftProper
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}) := by
    obtain ⟨R⟩ := hEnrSSet.cotensored
    rw [isLeftProper_iff]
    intro F G F' G' i j j' i' sq hi hj
    rw [weakEquivalence_iff, (strictPresheafModel B).weakEquivalences_eq]
    intro x
    have : PreservesColimitsOfShape WalkingSpan
        (EnrichedFunctorCategory.evaluation (C := NativeCoherentOpposite.O B) (A := SSet.{u}) x) :=
      R.evaluation_preservesColimitsOfShape x
    have hi' : Cofibration ((EnrichedFunctorCategory.evaluation x).map i) :=
      (cofibration_iff _).2 (hCofLe _ ((cofibration_iff i).1 hi) x)
    have hj' : WeakEquivalence ((EnrichedFunctorCategory.evaluation x).map j) := by
      have hjw := (weakEquivalence_iff j).1 hj
      rw [(strictPresheafModel B).weakEquivalences_eq] at hjw
      exact (weakEquivalence_iff _).2 (hjw x)
    exact (weakEquivalence_iff _).1
      ((isLeftProper_iff SSet.{u}).1 kanQuillen_isLeftProper
        (sq.map (EnrichedFunctorCategory.evaluation x)) hi' hj')
  exact ⟨hComb, hLP, hSimp⟩

end StrictPresheafModelProperties

/-! ### Section 2: Identification of the bifibrant coherent nerve with `printedPresheaves K` -/

section StrictPresheafNerveComparison

attribute [local instance] kanQuillenModelCategory

/-- Transporting a model structure along `forgetEnrichmentEquiv` preserves and reflects
cofibrancy of objects. -/
private theorem isCofibrant_forgetEnrichment_iff (C : Type (u + 1)) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (X : C) :
    (letI := transportModelToForgetEnrichment.{u, u + 1} C;
      IsCofibrant (ForgetEnrichment.of V X)) ↔ IsCofibrant X := by
  let := transportModelToForgetEnrichment.{u, u + 1} C
  exact isCofibrant_iff_of_equivalence (forgetEnrichmentEquiv.{u, u + 1} C)
    (fun _ _ _ ↦ Iff.rfl) (ForgetEnrichment.of V X)

/-- Transporting a model structure along `forgetEnrichmentEquiv` preserves and reflects
fibrancy of objects. -/
private theorem isFibrant_forgetEnrichment_iff (C : Type (u + 1)) [Category.{u} C]
    [EnrichedOrdinaryCategory V C] [ModelCategory C] (X : C) :
    (letI := transportModelToForgetEnrichment.{u, u + 1} C;
      IsFibrant (ForgetEnrichment.of V X)) ↔ IsFibrant X := by
  let := transportModelToForgetEnrichment.{u, u + 1} C
  exact isFibrant_iff_of_equivalence (forgetEnrichmentEquiv.{u, u + 1} C)
    (fun _ _ _ ↦ Iff.rfl) (ForgetEnrichment.of V X)

/-- Strict simplicial isomorphism identifying `nerve (BifibrantCategory E)` (for `E` carrying
the transported model structure on `U E`) with `enrichedNerve (bifibrantDiagrams (O B) ⊤)`
(the source of `PresheafModels.presheafStrictificationMap`). -/
def strictPresheafBifibrantNerveIso (B : SmallSimplicialCategory.{u}) :
    letI := (strictPresheafModel B).model
    letI := transportModelToForgetEnrichment.{u, u + 1}
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})
    nerve (BifibrantCategory
        (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})) ≅
      enrichedNerve (bifibrantDiagrams (NativeCoherentOpposite.O B)
        (⊤ : ObjectProperty SSet.{u})).FullSubcategory := by
  let := (strictPresheafModel B).model
  let := transportModelToForgetEnrichment.{u, u + 1}
    (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})
  let E := EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}
  let toDiag : EnrichedFunctor V (U (BifibrantCategory E))
      (U (bifibrantDiagrams (NativeCoherentOpposite.O B)
        (⊤ : ObjectProperty SSet.{u})).FullSubcategory) :=
    { obj X := ForgetEnrichment.of V
        ⟨(ForgetEnrichment.to V X).val, fun _ ↦ trivial,
          (isCofibrant_forgetEnrichment_iff E _).1 (ForgetEnrichment.to V X).property.1,
          (isFibrant_forgetEnrichment_iff E _).1 (ForgetEnrichment.to V X).property.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  let ofDiag : EnrichedFunctor V
      (U (bifibrantDiagrams (NativeCoherentOpposite.O B)
        (⊤ : ObjectProperty SSet.{u})).FullSubcategory)
      (U (BifibrantCategory E)) :=
    { obj X := ForgetEnrichment.of V
        ⟨(ForgetEnrichment.to V X).obj,
          (isCofibrant_forgetEnrichment_iff E _).2 (ForgetEnrichment.to V X).property.2.1,
          (isFibrant_forgetEnrichment_iff E _).2 (ForgetEnrichment.to V X).property.2.2⟩
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp _ _ _ := by
        change eComp V _ _ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp V _ _ _
        simp only [id_tensorHom_id, Category.id_comp, Category.comp_id] }
  exact
    { hom :=
        { app _ := ↾fun s ↦ s.comp V toDiag
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      inv :=
        { app _ := ↾fun s ↦ s.comp V ofDiag
          naturality _ _ _ := by
            apply ConcreteCategory.hom_ext; intro s
            exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _ }
      hom_inv_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp)
      inv_hom_id := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro s
        exact EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ by
          change ((s.map _ _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ eqToHom _ = s.map _ _
          simp) }

/-- **Presheaf model presentation for arbitrary small simplicial sets (via HTT Proposition 5.1.1.1).**
For every small simplicial set `K : SSet.{u}`, letting `B = coherentRealization.obj K`, the
bifibrant coherent nerve of the strict projective Kan–Quillen model category
`EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}` is categorically
equivalent to `printedPresheaves K`. -/
theorem exists_categoricalEquivalence_strictPresheafBifibrantNerve_printedPresheaves
    (K : SSet.{u}) :
    let B := coherentRealization.obj K
    letI := (strictPresheafModel B).model
    letI := transportModelToForgetEnrichment.{u, u + 1}
      (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})
    ∃ p : nerve (BifibrantCategory
          (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})) ⟶
        printedPresheaves K,
      SSet.categoricalEquivalences p := by
  let B := coherentRealization.obj K
  let := (strictPresheafModel B).model
  let := transportModelToForgetEnrichment.{u, u + 1}
    (EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u})
  have hId : SimplicialFunctor.IsGeometricEquivalence (𝟙 B) :=
    (JoyalBergner.bergnerWeakEquivalences_iff (𝟙 B)).1
      ⟨fun _ _ ↦ simplicialGeometricWeakEquivalences.id_mem _,
        Functor.essSurj_of_surj fun y ↦ ⟨y, rfl⟩⟩
  have hCat : SimplicialMap.IsCategoricalEquivalence (presheafStrictificationMap (𝟙 B)) :=
    presheafStrictificationMap_isCategoricalEquivalence (𝟙 B) hId
  exact ⟨(strictPresheafBifibrantNerveIso B).hom ≫ presheafStrictificationMap (𝟙 B),
    SSet.categoricalEquivalences.comp_mem _ _
      (SSet.categoricalEquivalences.of_isIso _)
      hCat.categoricalEquivalences⟩

end StrictPresheafNerveComparison

/-! ### Section 3: Unconditional `(1) ⇒ (2)` and full HTT Proposition A.3.7.6 -/

section FullPropositionA376

attribute [local instance] kanQuillenModelCategory

/-- Given a left proper combinatorial simplicial model category `M : Type (u + 1)` whose bifibrant
coherent nerve is categorically equivalent to `printedPresheaves K`, every presentable ∞-category
`𝒞` realized as an accessible reflective localization `L : printedPresheaves K ⇄ 𝒞 : R` is
categorically equivalent to `N((WithModel M loc.model)°)` for a left proper combinatorial
simplicial left Bousfield localization `loc` of `U M`. -/
theorem exists_bousfieldModel_of_presentable_presheafModel
    (K : SSet.{u}) (M : Type (u + 1)) [EnrichedCategory V M] [ModelCategory (U M)]
    (T : SimplicialTensorCotensor (C := U M)) (hT : T.IsModelCompatible)
    (hComb : IsCombinatorialModelCategory.{u} (U M))
    (hLP : IsLeftProper (U M))
    {p : nerve (BifibrantCategory M) ⟶ printedPresheaves K}
    (hp : SSet.categoricalEquivalences p)
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (h𝒞 : IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞)
    {L : printedPresheaves K ⟶ 𝒞} {R : 𝒞 ⟶ printedPresheaves K}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hRFF : SimplicialMap.IsFullyFaithful R) :
    ∃ loc : LeftBousfieldLocalization (U M),
      IsCombinatorialModelCategory.{u} (U (WithModel M loc.model)) ∧
      IsSimplicialModelCategory.{u} (U (WithModel M loc.model)) ∧
      IsLeftProper (U (WithModel M loc.model)) ∧
      ∃ f : 𝒞 ⟶ nerve (BifibrantCategory (WithModel M loc.model)),
        SSet.categoricalEquivalences f := by
  have hSimp : IsSimplicialModelCategory.{u} (U M) := ⟨T, hT⟩
  have : (nerve (BifibrantCategory M)).Quasicategory := bifibrantNerve_quasicategory M hSimp
  have : (bifibrantNerve (U M)).Quasicategory := BifibrantNerve.quasicategory hSimp
  have : (printedPresheaves K).Quasicategory := functorSimplicialSet_quasicategory _ _
  let isoN := bifibrantNerveIsoNerveBifibrantCategory M
  obtain ⟨q, hpq, hqp⟩ := (SSet.categoricalEquivalences_iff_exists_inverse p).1 hp
  have hpqH : AreHomotopic (p ≫ q) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hpq
  have hqpH : AreHomotopic (q ≫ p) (𝟙 _) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hqp
  have hpAdj : IsQuasicategoryLeftAdjoint p q :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id hpqH hqpH
  have hIsoAdj : IsQuasicategoryLeftAdjoint isoN.hom isoN.inv :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Iso.hom_inv_id]; exact .refl _) (by rw [Iso.inv_hom_id]; exact .refl _)
  have hqCat : SSet.categoricalEquivalences q :=
    (SSet.categoricalEquivalences_iff_exists_inverse q).2 ⟨p, hqp, hpq⟩
  have hqFF : SimplicialMap.IsFullyFaithful q :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences q hqCat)).1
  have hIsoInvFF : SimplicialMap.IsFullyFaithful isoN.inv :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso isoN.inv)).1
  have hAdjN : IsQuasicategoryLeftAdjoint (p ≫ L) (R ≫ q) :=
    isQuasicategoryLeftAdjoint_comp p L q R hpAdj hAdj
  have hRFFN : SimplicialMap.IsFullyFaithful (R ≫ q) := hRFF.comp hqFF
  let L' : bifibrantNerve (U M) ⟶ 𝒞 := isoN.hom ≫ p ≫ L
  let R' : 𝒞 ⟶ bifibrantNerve (U M) := (R ≫ q) ≫ isoN.inv
  have hAdj' : IsQuasicategoryLeftAdjoint L' R' :=
    isQuasicategoryLeftAdjoint_comp isoN.hom (p ≫ L) isoN.inv (R ≫ q) hIsoAdj hAdjN
  have hRFF' : SimplicialMap.IsFullyFaithful R' := hRFFN.comp hIsoInvFF
  have hLocEndo : IsLocalizationEndofunctor (L' ≫ R') :=
    ⟨𝒞, inferInstance, L', R', hAdj', hRFF', NaturallyEquivalent.refl _⟩
  have hPresM : IsPresentableQuasicategory.{u, u + 1} (nerve (BifibrantCategory M)) :=
    (isPresentableQuasicategory_printedPresheaves K).of_categoricalEquivalences hqCat
  have hPresBN : IsPresentableQuasicategory.{u, u + 1} (bifibrantNerve (U M)) :=
    hPresM.of_categoricalEquivalences (SSet.categoricalEquivalences.of_isIso isoN.inv)
  have hIndN : IsIndAccessible.{u} (bifibrantNerve (U M)) :=
    (isPresentableQuasicategory_iff_isIndAccessible.1 hPresBN).1
  have hTfae23 : (∃ (D : SSet.{u + 1}) (_ : D.Quasicategory)
      (f : bifibrantNerve (U M) ⟶ D) (g : D ⟶ bifibrantNerve (U M)),
      IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
        IsIndAccessible.{u} D ∧ NaturallyEquivalent (f ≫ g) (L' ≫ R')) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L' ≫ R') κ) :=
    (isIndAccessible_essentialImageSubcategory_tfae hIndN _ hLocEndo).out 2 3
  have hAcc : ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} (L' ≫ R') κ :=
    hTfae23.1 ⟨𝒞, inferInstance, L', R', hAdj', hRFF', h𝒞.1, NaturallyEquivalent.refl _⟩
  have hS₀Ex : ∃ S₀ : Set ((Δ[1] : SSet.{u + 1}) ⟶ bifibrantNerve (U M)),
      S₀ ⊆ invertedArrows (L' ≫ R') ∧ Small.{u} S₀ ∧
        ∀ z, LocalEquivalences.IsLocal S₀ z →
          LocalEquivalences.IsLocal (invertedArrows (L' ≫ R')) z :=
    ((IsLocalizationEndofunctor.isIndAccessible_tfae hLocEndo hIndN).out 2 3).1 hAcc
  obtain ⟨S₀, hS₀sub, hS₀small, hS₀loc⟩ := hS₀Ex
  let E : Set ((Δ[1] : SSet.{u + 1}) ⟶ nerve (BifibrantCategory M)) :=
    Set.range (fun s : S₀ ↦ s.1 ≫ isoN.hom)
  let : Small.{u} E := small_range (fun s : S₀ ↦ s.1 ≫ isoN.hom)
  obtain ⟨loc, hCombM, hSimpM, hLM, ⟨isoLoc⟩, -⟩ :=
    exists_combinatorialSimplicialModel_of_smallEdgeSet T hT hComb hLP E
  have hMapsEq : edgeMorphismProperty (A := M) E =
      BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1) := by
    have hArrowEdgeEq {x₁ y₁ x₂ y₂ : (nerve (BifibrantCategory M)) _⦋0⦌}
        (e₁ : Edge x₁ y₁) (e₂ : Edge x₂ y₂) (h : e₁.edge = e₂.edge) :
        CategoryTheory.Arrow.mk (homOfNerveEdge (C := U (BifibrantCategory M)) e₁) =
          CategoryTheory.Arrow.mk (homOfNerveEdge (C := U (BifibrantCategory M)) e₂) := by
      have hx : x₁ = x₂ := e₁.src_eq.symm.trans (h ▸ e₂.src_eq)
      have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans (h ▸ e₂.tgt_eq)
      subst hx hy
      obtain rfl : e₁ = e₂ := Edge.ext h
      rfl
    have hArrowEq (s : S₀) :
        CategoryTheory.Arrow.mk (edgeUnderlyingHom (A := M) (s.1 ≫ isoN.hom)) =
          CategoryTheory.Arrow.mk (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv s.1))) := by
      let e0 := Edge.mk' (SSet.yonedaEquiv s.1)
      let eN := edgeOfSimplicialMap (s.1 ≫ isoN.hom)
      have hEdge : eN.edge = (e0.map isoN.hom).edge := SSet.yonedaEquiv_comp s.1 isoN.hom
      have hHomEq := hArrowEdgeEq eN (e0.map isoN.hom) hEdge
      have hApply := congrArg ((bifibrantInclusion M).forget.mapArrow.obj) hHomEq
      refine hApply.trans ?_
      change CategoryTheory.Arrow.mk ((bifibrantInclusion M).forget.map
          (homOfNerveEdge (C := U (BifibrantCategory M)) (e0.map isoN.hom))) = _
      rw [bifibrantInclusion_homOfNerveEdge_map_isoN M e0]
      rfl
    ext X Y f
    constructor
    · rintro ⟨⟨_, ⟨s, rfl⟩⟩⟩
      have hmem : CategoryTheory.Arrow.mk (BifibrantNerve.morphism (Edge.mk' (SSet.yonedaEquiv s.1))) ∈
          (BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1)).toSet :=
        MorphismProperty.ofHoms.mk s
      rw [← hArrowEq s] at hmem
      exact hmem
    · rintro ⟨s⟩
      have hmem : CategoryTheory.Arrow.mk (edgeUnderlyingHom (A := M) (s.1 ≫ isoN.hom)) ∈
          (edgeMorphismProperty (A := M) E).toSet :=
        MorphismProperty.ofHoms.mk (f := fun a : E ↦ edgeUnderlyingHom (A := M) a.1)
          ⟨s.1 ≫ isoN.hom, ⟨s, rfl⟩⟩
      rw [hArrowEq s] at hmem
      exact hmem
  have hPropEq : essentialImageProperty (R ≫ q) = edgeLocalObjectProperty (A := M) E := by
    rw [← bousfieldLocalObjectProperty_edgeMorphismProperty T hT E, hMapsEq]
    ext x
    induction x using HomotopyCategory.rec with | mk z =>
    let z' := isoN.inv.app (op ⦋0⦌) z
    have hEssIff : essentialImageProperty (R ≫ q) (HomotopyCategory.mk z) ↔
        essentialImageProperty R' (HomotopyCategory.mk z') := by
      constructor
      · rintro ⟨w, ⟨ew⟩⟩
        exact ⟨w, ⟨(mapHomotopyCategory isoN.inv).mapIso ew⟩⟩
      · rintro ⟨w, ⟨ew⟩⟩
        induction w using HomotopyCategory.rec with | mk w =>
        refine ⟨HomotopyCategory.mk w, ⟨eqToIso ?_ ≪≫ (mapHomotopyCategory isoN.hom).mapIso ew ≪≫
          eqToIso ?_⟩⟩
        · change HomotopyCategory.mk ((R ≫ q).app (op ⦋0⦌) w) =
            HomotopyCategory.mk (((R ≫ q) ≫ isoN.inv ≫ isoN.hom).app (op ⦋0⦌) w)
          rw [Iso.inv_hom_id, Category.comp_id]
        · change HomotopyCategory.mk ((isoN.inv ≫ isoN.hom).app (op ⦋0⦌) z) = HomotopyCategory.mk z
          rw [Iso.inv_hom_id]; rfl
    have hEssLoc : essentialImageProperty R' (HomotopyCategory.mk z') ↔
        LocalEquivalences.IsLocal S₀ z' := by
      obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L' R').1 hAdj'
      rw [← essentialImageProperty_comp_eq_of_adjoint hRFF' η hη,
        ← IsLocalizationEndofunctor.isLocal_invertedArrows_iff hLocEndo]
      exact ⟨fun hz ↦ by
        rw [LocalEquivalences.isLocal_iff_nativePrecomposition] at hz ⊢
        exact fun f hf ↦ hz f (hS₀sub hf), hS₀loc z'⟩
    have hLocRange : LocalEquivalences.IsLocal S₀ z' ↔
        LocalizationLeftAdjoints.IsLocal (fun s : S₀ ↦ s.1) z' := by
      simpa only [Subtype.range_coe] using
        isSLocalObject_range_iff_localizationLeftAdjoints (fun s : S₀ ↦ s.1) z'
    have hLocFib : LocalEquivalences.IsLocal S₀ z' ↔
        IsFibrantMappingLocal T hT
          (bousfieldGenerators (BifibrantNerve.underlyingMaps (fun s : S₀ ↦ s.1)))
          (BifibrantNerve.object z') :=
      hLocRange.trans (BifibrantNerve.isLocal_iff_isFibrantMappingLocal T hT (fun s : S₀ ↦ s.1) z')
    exact hEssIff.trans (hEssLoc.trans (hLocFib.trans
      (bousfieldLocalObjectProperty_iff_isFibrantMappingLocal T hT _ z).symm))
  let eSub : (fullSubcategory (nerve (BifibrantCategory M))
        (essentialImageProperty (R ≫ q)) : SSet.{u + 1}) ≅
      (fullSubcategory (nerve (BifibrantCategory M))
        (edgeLocalObjectProperty (A := M) E) : SSet.{u + 1}) :=
    eqToIso (congrArg (fun P ↦ (fullSubcategory (nerve (BifibrantCategory M)) P :
      SSet.{u + 1})) hPropEq)
  exact ⟨loc, hCombM, hSimpM, hLM, toEssentialImage (R ≫ q) ≫ eSub.hom ≫ isoLoc.inv,
    SSet.categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_toEssentialImage hRFFN)
      (SSet.categoricalEquivalences.comp_mem _ _
        (SSet.categoricalEquivalences.of_isIso eSub.hom)
        (SSet.categoricalEquivalences.of_isIso isoLoc.inv))⟩

/-- **HTT Proposition A.3.7.6, unconditional `(1) ⇒ (2)` (with left properness).**
Every presentable ∞-category `𝒞 : SSet.{u + 1}` (in the literal HTT Def. 5.4.2.1 / 5.5.0.1 sense)
is categorically equivalent to `N(A°)` for a left proper combinatorial simplicial model category
`A : Type (u + 1)`. -/
theorem exists_leftProperCombinatorialSimplicialModel_of_isPresentable
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (h𝒞 : IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞) :
    ∃ (A : Type (u + 1)) (_ : EnrichedCategory SSet.{u} A)
      (_ : ModelCategory (ForgetEnrichment SSet.{u} A)),
      IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      IsLeftProper (ForgetEnrichment SSet.{u} A) ∧
      ∃ e : 𝒞 ⟶ nerve (BifibrantCategory A), SSet.categoricalEquivalences e := by
  have hP𝒞 : IsPresentableQuasicategory.{u, u + 1} 𝒞 :=
    isPresentableQuasicategory_iff_isIndAccessible.2 h𝒞
  obtain ⟨K, -, L, R, hAdj, hRFF, -⟩ :=
    ElementaryToposCartesianClosed.exists_presheafLocalization_of_isPresentable hP𝒞
  let B := coherentRealization.obj K
  let M := EnrichedFunctorCategory SSet.{u} (NativeCoherentOpposite.O B) SSet.{u}
  let : ModelCategory M := (strictPresheafModel B).model
  let : ModelCategory (U M) := transportModelToForgetEnrichment.{u, u + 1} M
  obtain ⟨hCombOrig, hLPOrig, ⟨T₀, hT₀⟩⟩ := strictPresheafModel_isCombinatorial_leftProper_simplicial B
  have hComb : IsCombinatorialModelCategory.{u} (U M) :=
    isCombinatorialModelCategory_forgetEnrichment M hCombOrig
  have hLP : IsLeftProper (U M) := isLeftProper_forgetEnrichment M hLPOrig
  let T := transportTensorCotensorToForgetEnrichment.{u, u + 1} M T₀
  have hT : T.IsModelCompatible :=
    transportTensorCotensorToForgetEnrichment_isModelCompatible M T₀ hT₀
  obtain ⟨p, hp⟩ := exists_categoricalEquivalence_strictPresheafBifibrantNerve_printedPresheaves K
  obtain ⟨loc, hCombLoc, hSimpLoc, hLPLoc, e, he⟩ :=
    exists_bousfieldModel_of_presentable_presheafModel K M T hT hComb hLP hp h𝒞 hAdj hRFF
  exact ⟨WithModel M loc.model, inferInstance, inferInstance, hCombLoc, hSimpLoc, hLPLoc, e, he⟩

/-- **HTT Proposition A.3.7.6, unconditional `(1) ⇒ (2)`.**
Every presentable ∞-category `𝒞 : SSet.{u + 1}` is categorically equivalent to `N(A°)` for some
combinatorial simplicial model category `A : Type (u + 1)`. -/
theorem exists_combinatorialSimplicialModel_of_isPresentable
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory]
    (h𝒞 : IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞) :
    ∃ (A : Type (u + 1)) (_ : EnrichedCategory SSet.{u} A)
      (_ : ModelCategory (ForgetEnrichment SSet.{u} A)),
      IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
      ∃ e : 𝒞 ⟶ nerve (BifibrantCategory A), SSet.categoricalEquivalences e := by
  obtain ⟨A, hEnr, hMod, hComb, hSimp, -, e, he⟩ :=
    exists_leftProperCombinatorialSimplicialModel_of_isPresentable h𝒞
  exact ⟨A, hEnr, hMod, hComb, hSimp, e, he⟩

/-- **HTT Proposition A.3.7.6 (literal HTT Def. 5.4.2.1 / 5.5.0.1).**
Let `𝒞` be an ∞-category (`𝒞 : SSet.{u + 1}` with `[𝒞.Quasicategory]`). The following conditions
are equivalent:
1. `𝒞` is presentable (`IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞`).
2. There exists a combinatorial simplicial model category `A : Type (u + 1)` (enriched in
   `SSet.{u}`) and a categorical equivalence `𝒞 ⟶ N(A°)`. -/
theorem isPresentable_iff_exists_combinatorialSimplicialModel
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory] :
    (IsIndAccessible.{u} 𝒞 ∧ PresheafAmbient.AdmitsSmallColimits.{u, u + 1} 𝒞) ↔
      ∃ (A : Type (u + 1)) (_ : EnrichedCategory SSet.{u} A)
        (_ : ModelCategory (ForgetEnrichment SSet.{u} A)),
        IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
        IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
        ∃ e : 𝒞 ⟶ nerve (BifibrantCategory A), SSet.categoricalEquivalences e := by
  constructor
  · exact exists_combinatorialSimplicialModel_of_isPresentable
  · rintro ⟨A, _, _, hComb, hSimp, e, he⟩
    exact isPresentableQuasicategory_of_combinatorialSimplicialModel A hComb hSimp he

/-- **HTT Proposition A.3.7.6 (`IsPresentableQuasicategory` formulation).**
An ∞-category `𝒞 : SSet.{u + 1}` satisfies `IsPresentableQuasicategory.{u, u + 1} 𝒞` if and only
if there exists a combinatorial simplicial model category `A : Type (u + 1)` and a categorical
equivalence `𝒞 ⟶ N(A°)`. -/
theorem isPresentableQuasicategory_iff_exists_combinatorialSimplicialModel
    {𝒞 : SSet.{u + 1}} [𝒞.Quasicategory] :
    IsPresentableQuasicategory.{u, u + 1} 𝒞 ↔
      ∃ (A : Type (u + 1)) (_ : EnrichedCategory SSet.{u} A)
        (_ : ModelCategory (ForgetEnrichment SSet.{u} A)),
        IsCombinatorialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
        IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} A) ∧
        ∃ e : 𝒞 ⟶ nerve (BifibrantCategory A), SSet.categoricalEquivalences e :=
  isPresentableQuasicategory_iff_isIndAccessible.trans
    isPresentable_iff_exists_combinatorialSimplicialModel

end FullPropositionA376

end HigherToposTheory.CombinatorialModelPresentability
