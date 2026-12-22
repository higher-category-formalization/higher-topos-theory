module

import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLocalizationUniversal
import HigherToposTheory.Chapter3.EnrichedModel.AllWeakModel
import HigherToposTheory.Chapter3.EnrichedModel.KanEnrichedWeakEquivalence
import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.WeakContractibility
import HigherToposTheory.Chapter5.FilteredContractible
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Inverting the arrow of the simplicial walking arrow

Localizing the simplicial category `[1]` at its nonidentity arrow gives a simplicial
category weakly equivalent to the walking isomorphism. The arrow is not invertible in the
homotopy category of `[1]`, so `[1] ⟶ [1][W⁻¹]` is not a weak equivalence, and the identity
of `[1]` does not factor through it in the homotopy category of simplicial categories.

The second example has all morphisms of sets as weak equivalences of the base. All
hypotheses of the localization theorems hold there, including the invertibility hypothesis.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

namespace EnrichedLocalizationExamples

section Simplicial

open scoped SSet.modelCategoryQuillen Simplicial

private abbrev V := SSet.{0}
local instance : ModelCategory V := kanQuillenModelCategory

private abbrev A := EnrichedCat.{0,1,0} V
private abbrev interval : A := walkingArrow (𝟙_ V)
private abbrev groupoid : A := walkingIsomorphism V
private abbrev forward : interval ⟶ groupoid := walkingArrowToIsomorphism V

/-- The family with one member, the nonidentity arrow of `[1]`. -/
private abbrev arrow : PUnit.{1} → (interval ⟶ interval) := fun _ ↦ 𝟙 interval

private theorem initial_not_weaklyContractible (f : (⊥_ V) ⟶ 𝟙_ V) : ¬ WeakEquivalence f := by
  intro h
  let p : 𝟙_ V ⟶ (Δ[0] : V) := SSet.stdSimplex.isTerminalObj₀.from _
  let q : (Δ[0] : V) ⟶ 𝟙_ V := SemiCartesianMonoidalCategory.toUnit _
  have : IsIso p := ⟨q, SemiCartesianMonoidalCategory.toUnit_unique _ _,
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hp : (weakEquivalences V) (f ≫ p) := (weakEquivalences V).comp_mem _ _
    ((weakEquivalence_iff f).1 h) ((weakEquivalences V).of_isIso p)
  have hc : IsWeaklyContractible (⊥_ V) := by
    have e : f ≫ p = SSet.stdSimplex.isTerminalObj₀.from _ :=
      SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e] at hp
    exact hp
  obtain ⟨x⟩ := hc.nonempty
  exact ((initial.to ((Functor.const _).obj PEmpty : V)).app _ x).elim

/-- The hypotheses are those of the model structure of HTT Proposition A.3.2.4, for chosen
generators `a` of the cofibrations of simplicial sets, and the invertibility hypothesis. -/
example (M : ModelCategory A) (hMonoidal : (weakEquivalences V).IsMonoidal)
    {J : Type} {L R : J → V} (a : ∀ j, L j ⟶ R j) :
    letI := M
    letI := hMonoidal
    haveI : HasCoproducts.{0} A := EnrichedCoproducts.hasCoproducts
    weakSaturation.{0} (ofHoms a) = cofibrations V →
    cofibrations A = weakSaturation.{0} (ofHoms (enrichedGenerator.{0,0,1} L R a)) →
    weakEquivalences A = enrichedWeakEquivalences V →
    IsLeftProper A → EnrichedInvertibility (V := V) →
    ∃ (E : A) (i : interval ⟶ E) (q : enrichedLocalization i arrow ⟶ groupoid),
      Cofibration i ∧ WeakEquivalence q ∧ toEnrichedLocalization i arrow ≫ q = forward ∧
      ¬ WeakEquivalence (toEnrichedLocalization i arrow) ∧
      ¬ ∃ χ : (toHoEnrichedCat V).obj (enrichedLocalization i arrow) ⟶
        (toHoEnrichedCat V).obj interval,
          (toHoEnrichedCat V).map (toEnrichedLocalization i arrow) ≫ χ = 𝟙 _ := by
  let := M
  let := hMonoidal
  have : HasCoproducts.{0} A := EnrichedCoproducts.hasCoproducts
  intro hI hC hW hProper hInvert
  have : IsCofibrant (𝟙_ V) := (cofibration_iff _).2 (inferInstanceAs (Mono (initial.to (𝟙_ V))))
  have : IsCofibrant interval := isCofibrant_walkingArrow_unit a hI hC
  let d := MorphismProperty.factorizationData (cofibrations A) (trivialFibrations A) forward
  let : Cofibration d.i := (cofibration_iff _).2 d.hi
  let : WeakEquivalence d.p := (weakEquivalence_iff _).2 d.hp.2
  let q : enrichedLocalization d.i arrow ⟶ groupoid :=
    enrichedLocalizationDesc forward (fun _ ↦ d.p) fun _ ↦ by
      rw [Category.id_comp]
      exact d.fac
  let c := enrichedLocalizationCell d.i arrow PUnit.unit
  let r : enrichedLocalization d.i arrow ⟶ d.Z :=
    enrichedLocalizationDesc d.i (fun _ ↦ 𝟙 _) fun _ ↦ by
      rw [Category.id_comp, Category.comp_id]
  have hc : d.i ≫ c = toEnrichedLocalization d.i arrow :=
    (enrichedLocalizationCell_condition d.i arrow PUnit.unit).trans (Category.id_comp _)
  have : IsIso c := by
    refine ⟨r, enrichedLocalizationCell_desc _ _ _ _, enrichedLocalization_hom_ext ?_ ?_⟩
    · rw [toEnrichedLocalization_desc_assoc, hc, Category.comp_id]
    · rintro ⟨⟩
      rw [enrichedLocalizationCell_desc_assoc, Category.id_comp, Category.comp_id]
  have hq : WeakEquivalence q := by
    have h : c ≫ q = d.p := enrichedLocalizationCell_desc _ _ _ _
    have : WeakEquivalence (c ≫ q) := h ▸ inferInstance
    exact weakEquivalence_of_precomp c q
  have hJq : toEnrichedLocalization d.i arrow ≫ q = forward := toEnrichedLocalization_desc _ _ _
  have hJ : ¬ WeakEquivalence (toEnrichedLocalization d.i arrow) := by
    intro hJ
    have h : WeakEquivalence forward := hJq ▸ inferInstance
    rw [weakEquivalence_iff, hW] at h
    exact initial_not_weaklyContractible _ (h.1 WalkingArrow.Obj.target WalkingArrow.Obj.source)
  refine ⟨d.Z, d.i, q, inferInstance, hq, hJq, hJ, ?_⟩
  rintro ⟨χ, hχ⟩
  refine hJ ((weakEquivalence_toEnrichedLocalization_iff d.i arrow hW hProper hInvert
    d.p d.fac).2 fun w ↦ ?_)
  have h := (enrichedLocalization_precomp_range hW hProper hInvert d.i d.p d.fac arrow
    interval).subset ⟨χ, hχ⟩ w
  obtain ⟨b⟩ := inducedHoFunctor_map hW (𝟙 interval)
  have h' : IsIso ((inducedHoFunctor hW ((toHoEnrichedCat V).map (𝟙 interval))).map
      (localizedClassifiedEdge (arrow w))) := by
    exact ((toHoEnrichedCat V).map_id interval).symm ▸ h
  have h'' := (isIso_localizedClassifiedEdge_comp_iff (arrow w) (𝟙 interval)).2
    ((NatIso.isIso_map_iff b _).1 h')
  rwa [Category.comp_id] at h''

end Simplicial

section AllWeak

private def emptyToPoint : PEmpty ⟶ PUnit := ↾PEmpty.elim

private abbrev baseGenerators : MorphismProperty (Type) := ofHoms fun _ : Unit ↦ emptyToPoint

/-- The model structure on sets whose weak equivalences are all maps and whose cofibrations
are generated by the inclusion of the empty set in a point. -/
local instance : ModelCategory (Type) := by
  let S := baseGenerators
  let : HasFunctorialFactorization (weakSaturation.{0} S) S.rlp :=
    hasFunctorialFactorization_smallObject S
  let : IsWeakFactorizationSystem (weakSaturation.{0} S) S.rlp :=
    .mk' _ _ (fun f p hf hp ↦ weakSaturation_le_llp_rlp S f hf p hp)
  let : CategoryWithCofibrations (Type) := ⟨weakSaturation.{0} S⟩
  let : CategoryWithFibrations (Type) := ⟨S.rlp⟩
  let : CategoryWithWeakEquivalences (Type) := ⟨⊤⟩
  let : IsWeakFactorizationSystem (cofibrations (Type)) (trivialFibrations (Type)) := by
    change IsWeakFactorizationSystem (weakSaturation.{0} S) (S.rlp ⊓ ⊤)
    rw [inf_top_eq]
    infer_instance
  let : IsWeakFactorizationSystem (trivialCofibrations (Type)) (fibrations (Type)) := by
    change IsWeakFactorizationSystem (weakSaturation.{0} S ⊓ ⊤) S.rlp
    rw [inf_top_eq]
    infer_instance
  let : (weakEquivalences (Type)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (Type)).HasTwoOutOfThreeProperty
  exact ModelCategory.mk' (Type)

local instance (Z : Type) : PreservesColimitsOfSize.{0,0} (tensorRight Z) where
  preservesColimitsOfShape := preservesColimitsOfShape_of_natIso
    (show tensorLeft Z ≅ tensorRight Z from
      NatIso.ofComponents (fun T ↦ β_ Z T) (by intros; ext; rfl))

private theorem allWeak : weakEquivalences (Type) = ⊤ := rfl

local instance : (weakEquivalences (Type)).IsMonoidal := allWeak_isMonoidal allWeak

/-- All hypotheses of the localization theorems hold for this base. -/
example : ∃ M : ModelCategory (EnrichedCat.{0,1,0} (Type)), letI := M
    IsLeftProper (EnrichedCat.{0,1,0} (Type)) ∧
    weakEquivalences (EnrichedCat.{0,1,0} (Type)) = enrichedWeakEquivalences (Type) ∧
    EnrichedInvertibility (V := Type) ∧ IsCofibrant (walkingArrow.{0} (𝟙_ (Type))) ∧
    HasCoproducts.{0} (EnrichedCat.{0,1,0} (Type)) := by
  obtain ⟨_, _, _, _, _, M, hP, hC, hW, _⟩ :=
    exists_allWeak_enrichedModelCategory (fun _ : Unit ↦ emptyToPoint) allWeak
  let := M
  have : IsCofibrant (𝟙_ (Type)) := by
    rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
    intro X Y p hp
    have hp' : HasLiftingProperty emptyToPoint p := hp.1 _ ⟨()⟩
    refine ⟨fun {a b} _ ↦ ?_⟩
    let sq : CommSq (↾PEmpty.elim) emptyToPoint p b := ⟨by ext x; exact x.elim⟩
    exact .mk' ⟨sq.lift, initialIsInitial.hom_ext _ _, sq.fac_right⟩
  refine ⟨M, hP, hW, ?_, isCofibrant_walkingArrow_unit _ rfl hC,
    EnrichedCoproducts.hasCoproducts⟩
  intro C f _ _
  rw [weakEquivalence_iff, hW, enrichedWeakEquivalences_iff_nonempty allWeak]
  exact ⟨fun ⟨x⟩ ↦ ⟨(pushout.inr (walkingArrowToIsomorphism (Type)) f).obj x⟩,
    fun _ ↦ ⟨f.obj WalkingArrow.Obj.source⟩⟩

end AllWeak

end EnrichedLocalizationExamples
