module

public import HigherToposTheory.Chapter4.StrictEnrichedCoconeHomPresheaf
public import HigherToposTheory.Chapter1.EnrichedDiagramModels
public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
import all HigherToposTheory.Chapter1.EnrichedDiagramModels
import all HigherToposTheory.Chapter1.EnrichedNaturalTransformations
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
import HigherToposTheory.Chapter1.PerfectModelRecognition

/-!
# The native Kan–Quillen model on enriched presheaves

The coefficient tensors are the Cartesian products of the original
simplicial sets, and the coefficient cotensors are the internal Homs.
The injective diagram model acts on the existing enriched transformations.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) nativeKanOrdinaryEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) nativeKanEnrichment : EnrichedCategory SSet.{u} SSet.{u} :=
  enrichedCategorySelf SSet.{u}

local instance nativeKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem uncurry_comp_tensor {X Y Z K L : SSet.{u}}
    (g : K ⟶ (ihom X).obj Y) (f : L ⟶ (ihom Y).obj Z) :
    uncurry ((g ⊗ₘ f) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ (uncurry g ⊗ₘ f) ≫ (ihom.ev Y).app Z := by
  rw [uncurry_natural_left, MonoidalClosed.comp, uncurry_curry, uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, k, l⟩
  rfl

/-- Tensors in the native simplicial enrichment of simplicial sets. -/
@[expose] def kanEnrichedTensors : EnrichedTensors SSet.{u} SSet.{u} where
  tensor X K := X ⊗ K
  unit _ _ := curry (𝟙 _)
  represents X Y K L := by
    let e := ((ihom.adjunction (X ⊗ K)).homEquiv L Y).symm.trans
      (((α_ X K L).homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv (K ⊗ L) Y))
    convert e.bijective using 1
    funext f
    apply uncurry_injective
    change uncurry ((curry (𝟙 (X ⊗ K)) ⊗ₘ f) ≫ MonoidalClosed.comp X (X ⊗ K) Y) =
      uncurry (curry ((α_ X K L).inv ≫ uncurry f))
    rw [uncurry_curry, uncurry_comp_tensor, uncurry_curry, id_tensorHom, uncurry_eq]

/-- Cotensors in the native simplicial enrichment of simplicial sets. -/
@[expose] def kanEnrichedCotensors : EnrichedCotensors SSet.{u} SSet.{u} where
  cotensor Y K := (ihom K).obj Y
  counit Y K := curry ((β_ ((ihom K).obj Y) K).hom ≫ (ihom.ev K).app Y)
  represents Y X K L := by
    let e₁ := ((ihom.adjunction X).homEquiv L ((ihom K).obj Y)).symm
    let e₂ := ((ihom.adjunction K).homEquiv (X ⊗ L) Y).symm
    let j : X ⊗ (L ⊗ K) ≅ K ⊗ (X ⊗ L) :=
      (α_ X L K).symm ≪≫ β_ (X ⊗ L) K
    let e := e₁.trans (e₂.trans
      ((j.symm.homCongr (Iso.refl Y)).trans ((ihom.adjunction X).homEquiv (L ⊗ K) Y)))
    convert e.bijective using 1
    funext f
    apply uncurry_injective
    let Z := (ihom K).obj Y
    change uncurry ((f ⊗ₘ curry ((β_ Z K).hom ≫ (ihom.ev K).app Y)) ≫
      MonoidalClosed.comp X Z Y) =
      uncurry (curry (((α_ X L K).inv ≫ (β_ (X ⊗ L) K).hom) ≫ uncurry (uncurry f)))
    rw [uncurry_curry, uncurry_comp_tensor, tensorHom_def]
    simp only [Category.assoc]
    congr 1
    have h : Z ◁ curry ((β_ Z K).hom ≫ (ihom.ev K).app Y) ≫ (ihom.ev Z).app Y =
        (β_ Z K).hom ≫ (ihom.ev K).app Y :=
      (uncurry_eq _).symm.trans (uncurry_curry _)
    rw [h, BraidedCategory.braiding_naturality_left_assoc]
    rfl


private theorem kanTensor_homEquiv {X K Y : SSet.{u}} (f : X ⊗ K ⟶ Y) :
    kanEnrichedTensors.homEquiv X K Y f = curry f := by
  rw [EnrichedTensors.homEquiv_apply]
  change curry (𝟙 (X ⊗ K)) ≫ (ρ_ _).inv ≫
    (ihom X).obj (X ⊗ K) ◁ curry' f ≫ MonoidalClosed.comp X (X ⊗ K) Y = _
  rw [whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc, ← curry_natural_right, Category.id_comp]

private theorem kanTensor_parameterMap (X : SSet.{u}) {K L : SSet.{u}} (k : K ⟶ L) :
    (kanEnrichedTensors.tensorParameter X).map k = X ◁ k := by
  apply (kanEnrichedTensors.homEquiv X K (X ⊗ L)).injective
  calc
    _ = k ≫ kanEnrichedTensors.unit X L := by
      rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_tensorParameter_map]
    _ = _ := by
      rw [kanTensor_homEquiv]
      change k ≫ curry (𝟙 (X ⊗ L)) = _
      rw [← curry_natural_left, Category.comp_id]

private theorem kanTensor_coefficientMap {X Y : SSet.{u}} (f : X ⟶ Y) (K : SSet.{u}) :
    kanEnrichedTensors.coefficientMap f K = f ▷ K := by
  apply (kanEnrichedTensors.homEquiv X K (Y ⊗ K)).injective
  rw [EnrichedTensors.homEquiv_apply, EnrichedTensors.unit_coefficientMap, kanTensor_homEquiv]
  change curry (𝟙 (Y ⊗ K)) ≫ (λ_ _).inv ≫ curry' f ▷ _ ≫
    MonoidalClosed.comp X Y (Y ⊗ K) = _
  rw [curry'_whiskerRight_comp, Iso.inv_hom_id_assoc, curry_pre_app, Category.comp_id]

private theorem kanTensor_bifunctor :
    kanEnrichedTensors.{u}.tensorBifunctor = curriedTensor SSet.{u} := by
  have ho (X : SSet.{u}) : (kanEnrichedTensors.tensorBifunctor).obj X =
      (curriedTensor SSet.{u}).obj X :=
    CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ k ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact kanTensor_parameterMap X k)
  refine CategoryTheory.Functor.ext ho fun X Y f ↦ ?_
  apply NatTrans.ext
  funext K
  simp only [NatTrans.comp_app, eqToHom_app, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact kanTensor_coefficientMap f K

/-- The native enriched tensors satisfy the Kan–Quillen pushout-product axiom. -/
theorem kanEnrichedTensors_isModelCompatible : kanEnrichedTensors.{u}.IsModelCompatible := by
  unfold EnrichedTensors.IsModelCompatible
  rw [kanTensor_bifunctor]
  intro X Y K L i j P hi hj
  have h := kanQuillen_cartesian_pushoutProduct P ((cofibration_iff i).2 hi) ((cofibration_iff j).2 hj)
  exact ⟨(cofibration_iff _).1 h.1, fun hw ↦
    (h.2 (hw.imp ((weakEquivalence_iff i).2) ((weakEquivalence_iff j).2))).2⟩

private theorem kanBoundary_rlp : modelCategoryQuillen.I.{u}.rlp = trivialFibrations SSet.{u} := by
  rw [← rlp_monomorphisms]
  ext X Y f
  constructor
  · intro h
    let : Fibration f := (modelCategoryQuillen.fibration_iff f).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms f h)
    exact (mem_trivialFibrations_iff f).2 ⟨inferInstance, (weakEquivalence_iff f).2
      ((rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).1 h)⟩
  · intro h
    obtain ⟨hf, hw⟩ := (mem_trivialFibrations_iff f).1 h
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration f).2
      ((weakEquivalence_iff f).1 hw)

open StrictEnrichedCocone

private theorem kanIsCofibrant (K : SSet.{u}) : IsCofibrant K :=
  (isCofibrant_iff_of_isInitial (initial.to K) initialIsInitial).2
    ((modelCategoryQuillen.cofibration_iff _).2 inferInstance)

/-- The original projective model on native enriched presheaves. -/
theorem exists_nativeProjectivePresheafModel (B : SmallSimplicialCategory.{u}) :
    ∃ M : ModelCategory (Presheaves B), letI := M
      cofibrations (Presheaves B) = EnrichedFunctorCategory.projectiveCofibrations ∧
      weakEquivalences (Presheaves B) = EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (Presheaves B) = EnrichedFunctorCategory.projectiveFibrations := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  obtain ⟨M, _, hc, hw, hf, _, _⟩ :=
    EnrichedFunctorCategory.exists_projectiveEnrichedDiagramModel (C := Bᵒᵖ)
      kanEnrichedTensors kanEnrichedCotensors kanIsCofibrant
      kanEnrichedTensors_isModelCompatible _ _ kanBoundary_rlp
      modelCategoryQuillen.fibrations_eq.symm
  exact ⟨M, hc, hw, hf⟩

/-- The injective Kan–Quillen model on the literal category of enriched presheaves. -/
theorem exists_nativeInjectivePresheafModel (B : SmallSimplicialCategory.{u}) :
    ∃ M : ModelCategory (Presheaves B), letI := M
      cofibrations (Presheaves B) = EnrichedFunctorCategory.injectiveCofibrations ∧
      weakEquivalences (Presheaves B) = EnrichedFunctorCategory.diagramWeakEquivalences ∧
      fibrations (Presheaves B) = EnrichedFunctorCategory.injectiveFibrations := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  obtain ⟨M, _, _, _, _, _, hc, hw, hf, _, _⟩ :=
    EnrichedFunctorCategory.exists_injectiveEnrichedDiagramModel (C := Bᵒᵖ)
      kanEnrichedTensors kanEnrichedCotensors kanIsCofibrant
      kanEnrichedTensors_isModelCompatible _ _ kanBoundary_rlp
      modelCategoryQuillen.fibrations_eq.symm
  exact ⟨M, hc, hw, hf⟩

/-- The original enriched presheaf category has a terminal object. -/
theorem hasTerminal_nativePresheaves (B : SmallSimplicialCategory.{u}) :
    HasTerminal (Presheaves B) := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{u} SSet.{u} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  let : IsLocallyPresentable.{u} (Presheaves B) :=
    EnrichedFunctorCategory.isLocallyPresentable Bᵒᵖ kanEnrichedTensors kanEnrichedCotensors
  let : HasLimitsOfSize.{u, u} (Presheaves B) := hasLimitsOfSize_of_isLocallyPresentable
  infer_instance

/-- Factor the actual terminal transformation in the native injective model.
The resulting replacement arrow is a genuine enriched transformation, and its
weak-equivalence test is on the original simplicial values. -/
theorem exists_nativeInjectivePresheafReplacement {B : SmallSimplicialCategory.{u}}
    [HasTerminal (Presheaves B)] (P : SimplicialPresheaf B) :
    Nonempty (InjectivePresheafReplacement P) := by
  obtain ⟨M, _, hW, hF⟩ := exists_nativeInjectivePresheafModel B
  let := M
  let A₀ : Presheaves B := EnrichedFunctorCategory.of P
  let d := MorphismProperty.factorizationData (trivialCofibrations (Presheaves B))
    (fibrations (Presheaves B)) (terminal.from A₀)
  let r : P.Transformation d.Z.toEnrichedFunctor :=
    EnrichedFunctorCategory.homEquivBraidedUnit A₀ d.Z d.i
  refine ⟨⟨d.Z.toEnrichedFunctor, r, ?_, ?_⟩⟩
  · intro x
    have h : EnrichedFunctorCategory.diagramWeakEquivalences d.i := hW ▸ d.hi.2
    have hr : r.mapValue x = EnrichedFunctorCategory.component d.i (op x) := by
      unfold r EnrichedFunctorCategory.homEquivBraidedUnit
      rfl
    rw [hr]
    exact h (op x)
  · change EnrichedFunctorCategory.injectiveFibrations (terminal.from d.Z)
    rw [← hF, Subsingleton.elim (terminal.from d.Z) d.p]
    exact d.hp

end

end HigherToposTheory
