module

public import HigherToposTheory.Chapter4.DerivedConeMappingTests
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
public import HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import HigherToposTheory.Chapter1.DiagramModelStructures
import all HigherToposTheory.Chapter1.EnrichedDiagramModelCompatibility
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
# Kan–Quillen mapping tests for ordinary derived cones

Use the Cartesian tensors and internal Hom cotensors of the native Kan
model. The parametrized adjunctions must induce the given enriched universal
maps, not just some isomorphisms between the mapping spaces.

For the ordinary-index step of HTT Corollary 4.2.4.8, apply the derived
cone tests in the projective and injective models built from the given
generators. The conclusions are homotopy limits of the actual Hom cones
(Remark A.3.3.13), not yet claims about their coherent nerves.
-/

public section

open CategoryTheory Category EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MorphismProperty Opposite SSet
open MonoidalClosed (curry curry_natural_left)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory

noncomputable section

universe u v w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] nativeKanModel

section TensorCompatibility

variable {A : Type v} [Category.{w} A] [EnrichedOrdinaryCategory SSet.{u} A]
  (T : EnrichedTensors SSet.{u} A) (S : EnrichedCotensors SSet.{u} A)

private theorem tensorAdjunction_apply (X Y : A) (K : SSet.{u}) (f : T.tensor X K ⟶ Y) :
    (T.tensorParameterAdjunction X).homEquiv K Y f = T.homEquiv X K Y f := by
  unfold EnrichedTensors.tensorParameterAdjunction Adjunction.adjunctionOfEquivLeft
  erw [Adjunction.mkOfHomEquiv_homEquiv]
  rfl

private def tensorHomAdjunction : T.tensorBifunctor ⊣₂ eHomFunctor SSet.{u} A :=
  ParametrizedAdjunction.mk' T.tensorParameterAdjunction (by
    intro X Y f K Z g
    change (T.tensorParameterAdjunction X).homEquiv K Z (T.coefficientMap f K ≫ g) =
      (T.tensorParameterAdjunction Y).homEquiv K Z g ≫ eHomWhiskerRight SSet.{u} f Z
    rw [tensorAdjunction_apply, tensorAdjunction_apply, T.homEquiv_apply, T.homEquiv_apply,
      eHomWhiskerLeft_comp, T.unit_coefficientMap_assoc, ← eHom_whisker_exchange, assoc])

private theorem tensorHom_unit (X : A) (K : SSet.{u}) :
    ((tensorHomAdjunction T).adj X).unit.app K = T.unit X K := by
  change (T.tensorParameterAdjunction X).unit.app K = _
  have h := tensorAdjunction_apply T X (T.tensor X K) K (𝟙 _)
  erw [Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id, comp_id, T.homEquiv_apply,
    eHomWhiskerLeft_id, comp_id] at h
  exact h

private theorem cotensor_evaluation (Y : A) (K : SSet.{u}) :
    (tensorHomAdjunction T).homEquiv
      (((S.tensorCotensorParametrizedAdjunction T).adj K).counit.app Y) = S.counit Y K := by
  let X := S.cotensor Y K
  let f := (S.tensorCotensorAdjunction T K).counit.app Y
  change (T.tensorParameterAdjunction X).homEquiv K Y f = _
  rw [tensorAdjunction_apply]
  have h : S.tensorCotensorHomEquiv T K X Y f = 𝟙 X := by
    rw [← S.tensorCotensorAdjunction_homEquiv]
    erw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, id_comp]
  have he := congrArg (fun g : X ⟶ X ↦ S.homEquiv Y K (op X) g.op) h
  change S.homEquiv Y K (op X) ((S.homEquiv Y K (op X)).symm (T.homEquiv X K Y f)) = _ at he
  rw [Equiv.apply_symm_apply, S.homEquiv_apply, Quiver.Hom.unop_op, eHomWhiskerRight_id, comp_id] at he
  exact he

private def simplicialTensorData : SimplicialTensorCotensor (C := A) where
  tensor := T.tensorBifunctor
  cotensor := S.cotensorBifunctor T
  tensorHom := tensorHomAdjunction T
  tensorCotensor := S.tensorCotensorParametrizedAdjunction T
  isIso_tensor X Y K := by
    rw [tensorHom_unit]
    change IsIso (curry ((T.unit X K ⊗ₘ 𝟙 (T.tensor X K ⟶[SSet.{u}] Y)) ≫ eComp SSet.{u} X (T.tensor X K) Y))
    apply isIso_of_yoneda_map_bijective
    intro L
    let e := (T.equiv X (K := K) (L := L) (Y := Y)).trans
      ((ihom.adjunction K).homEquiv L (X ⟶[SSet.{u}] Y))
    convert e.bijective using 1
    funext f
    rw [← curry_natural_left, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, id_comp, comp_id]
    rfl
  isIso_cotensor X Y K := by
    rw [cotensor_evaluation]
    change IsIso (curry ((β_ K (X ⟶[SSet.{u}] S.cotensor Y K)).hom ≫
      (X ⟶[SSet.{u}] S.cotensor Y K) ◁ S.counit Y K ≫ eComp SSet.{u} X (S.cotensor Y K) Y))
    apply isIso_of_yoneda_map_bijective
    intro L
    let e := (Equiv.ofBijective _ (S.represents Y X K L)).trans
      (((β_ L K).homCongr (Iso.refl _)).trans ((ihom.adjunction K).homEquiv L (X ⟶[SSet.{u}] Y)))
    convert e.bijective using 1
    funext f
    rw [← curry_natural_left, BraidedCategory.braiding_naturality_right_assoc,
      ← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, comp_id, id_comp]
    change _ = curry ((β_ L K).inv ≫ _ ≫ 𝟙 _)
    rw [comp_id, SymmetricCategory.braiding_swap_eq_inv_braiding]
    rfl

/-- Enriched tensors satisfying the model pushout-product axiom and the
corresponding enriched cotensors provide the SM7 input of the cone tests. -/
theorem isSimplicialModelCategory_of_enrichedTensors [ModelCategory A]
    (h : T.IsModelCompatible) (S : EnrichedCotensors SSet.{u} A) :
    IsSimplicialModelCategory.{u} A := by
  refine ⟨simplicialTensorData T S, ?_, ?_⟩
  · intro X Y K L i j hi hj
    exact (cofibration_iff _).2 (h i j (Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j)
      ((cofibration_iff _).1 hi) ((cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff j).2 hj))).1
  · intro X Y K L i j hi hj hw
    have hp := h i j (Functor.PushoutObjObj.ofHasPushout T.tensorBifunctor i j)
      ((cofibration_iff _).1 hi) ((cofibration_iff _).1 ((modelCategoryQuillen.cofibration_iff j).2 hj))
    exact ⟨hp.1, hp.2 (hw.imp ((weakEquivalence_iff i).1) (fun hj' ↦
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj').2))⟩

end TensorCompatibility

section OrdinaryModels

variable {A : Type v} [Category.{w} A] [ModelCategory A]
  [EnrichedOrdinaryCategory SSet.{u} A] [IsLocallyPresentable.{u} A]
  (hA : IsSimplicialModelCategory.{u} A)
  (I₀ J₀ : MorphismProperty A) [IsSmall.{u} I₀] [IsSmall.{u} J₀]
  (hI₀ : I₀.rlp = trivialFibrations A) (hJ₀ : J₀.rlp = fibrations A)
  {I : Type u} [SmallCategory I] {F : I ⥤ A}

include hA hI₀ hJ₀

/-- The intrinsic projective test gives the Hom cone on the original opposite
index. No model structure on the functor category is required as input. -/
theorem isHomotopyLimit_contravariantHom_of_projectiveClasses [HasColimitsOfShape I A]
    (hF : projectiveCofibrations I A ((Functor.isInitialConst I initialIsInitial).to F))
    (c : Cocone F) [IsCofibrant c.pt] (hc : WeakEquivalence (colimit.desc F c))
    (W : A) [IsFibrant W] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} A).flip.obj W).mapCone c.op) := by
  let : ModelCategory (I ⥤ A) := projectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  obtain ⟨hf, hw, hi⟩ := projectiveDiagramModelCategory_classes I₀ J₀ hI₀ hJ₀ (J := I)
  let : IsCofibrant F := by
    rw [isCofibrant_iff_of_isInitial _ (Functor.isInitialConst I initialIsInitial),
      cofibration_iff, hi]
    exact hF
  exact isHomotopyLimit_contravariantHom_of_projectiveColimit hA hf hw c W

/-- The intrinsic injective test gives the Hom cone with the original legs,
using the injective model constructed from the two generating classes. -/
theorem isHomotopyLimit_covariantHom_of_injectiveClasses [HasLimitsOfShape I A]
    (hF : IsInjectivelyFibrant F) (c : Cone F) [IsFibrant c.pt] (hc : IsHomotopyLimit c)
    (W : A) [IsCofibrant W] :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{u} A W).mapCone c) := by
  obtain ⟨M, _, _, _, _, hi, hw, hf, _, _, _⟩ :=
    exists_injectiveDiagramModelCategory I A I₀ J₀ hI₀ hJ₀
  let : ModelCategory (I ⥤ A) := M
  let : IsFibrant F := by
    rw [isFibrant_iff_of_isTerminal _ (Functor.isTerminalConst I terminalIsTerminal),
      fibration_iff, hf]
    exact hF
  exact isHomotopyLimit_covariantHom_of_injectiveHomotopyLimit hA hi hw hf c hc W

end OrdinaryModels

attribute [local instance] nativeKanOrdinaryEnrichment

/-- SM7 for the actual Cartesian self-enrichment of the Kan–Quillen model. -/
theorem isSimplicialModelCategory_kanQuillen : IsSimplicialModelCategory.{u} SSet.{u} :=
  isSimplicialModelCategory_of_enrichedTensors kanEnrichedTensors
    kanEnrichedTensors_isModelCompatible kanEnrichedCotensors

variable {I : Type u} [SmallCategory I] {F : I ⥤ SSet.{u}}

private theorem kanLocallyPresentable : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

/-- The actual Kan–Quillen colimit test, evaluated by precomposition into `W`. -/
theorem isHomotopyLimit_kanQuillen_contravariantHom
    (hF : projectiveCofibrations I SSet.{u} ((Functor.isInitialConst I initialIsInitial).to F))
    (c : Cocone F) (hc : WeakEquivalence (colimit.desc F c)) (W : SSet.{u}) [IsFibrant W] :
    IsHomotopyLimit (((eHomFunctor SSet.{u} SSet.{u}).flip.obj W).mapCone c.op) := by
  let := kanLocallyPresentable.{u}
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let := kanIsCofibrant c.pt
  exact isHomotopyLimit_contravariantHom_of_projectiveClasses isSimplicialModelCategory_kanQuillen
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hF c hc W

/-- The actual Kan–Quillen limit test, evaluated by postcomposition out of `W`. -/
theorem isHomotopyLimit_kanQuillen_covariantHom
    (hF : IsInjectivelyFibrant F) (c : Cone F) [IsFibrant c.pt] (hc : IsHomotopyLimit c)
    (W : SSet.{u}) :
    IsHomotopyLimit ((enrichedHomFunctor SSet.{u} SSet.{u} W).mapCone c) := by
  let := kanLocallyPresentable.{u}
  let : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _
  let := kanIsCofibrant W
  exact isHomotopyLimit_covariantHom_of_injectiveClasses isSimplicialModelCategory_kanQuillen
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm hF c hc W

end

end HigherToposTheory
