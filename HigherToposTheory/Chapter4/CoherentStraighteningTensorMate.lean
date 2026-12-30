module

public import HigherToposTheory.Chapter4.CoherentStraighteningQuillen
public import HigherToposTheory.Chapter2.CoherentDiagramTensor
public import HigherToposTheory.Chapter2.ContravariantSimplicialModel

import all HigherToposTheory.Chapter2.CoherentDiagramTensor

import all HigherToposTheory.Chapter2.CoherentUnstraighteningProducts
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.KanSimplexCriterion
import all HigherToposTheory.Chapter4.FirstFiberWeakEquivalence
import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# Tensor comparison for the actual coherent unstraightening

The mate is obtained from the universal parameterized transformation and
the unit of the ordinary coherent straightening adjunction.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {S : SSet.{u}}

local notation "φ" => 𝟙 (coherentRealization.obj S)
local notation "St" => coherentStraighteningFunctor φ
local notation "Un" => coherentUnstraighteningFunctor φ
local notation "adj" => coherentStraighteningAdjunction φ

private abbrev universal (F : SimplicialPresheafDiagram (coherentRealization.obj S)) (K : SSet.{u}) :=
  SimplicialPresheafDiagram.tensorHomParameterizedEquiv F _ K (𝟙 _)

private theorem universal_app (F : SimplicialPresheafDiagram (coherentRealization.obj S))
    (K : SSet.{u}) (x : coherentRealization.obj S) :
    (universal F K).app x = SimplicialPresheafDiagram.component (𝟙 (F.tensorObject K)) x := by
  rfl

private def unstraighteningTensorMap (F : SimplicialPresheafDiagram (coherentRealization.obj S)) (K : SSet.{u}) :
    (sliceSimplicialTensor S K).obj ((Un).obj F) ⟶ (Un).obj (F.tensorObject K) :=
  Over.homMk (coherentUnstraighteningParameterizedMap F.presheaf φ (universal F K))
    (coherentUnstraighteningParameterizedMap_over _ _ _)

/-- The actual tensor mate, from straightening a product over the base to
the pointwise product of the straightening diagram. -/
def coherentStraighteningTensorMate (P : Over S) (K : SSet.{u}) :
    (St).obj ((sliceSimplicialTensor S K).obj P) ⟶ ((St).obj P).tensorObject K :=
  ((adj).homEquiv _ _).symm
    (sliceSimplicialTensorMap ((adj).unit.app P) (𝟙 K) ≫ unstraighteningTensorMap ((St).obj P) K)

/-- Project onto the original enriched diagram, forgetting its simplicial parameter. -/
def coherentDiagramTensorProjection (F : SimplicialPresheafDiagram (coherentRealization.obj S))
    (K : SSet.{u}) : F.tensorObject K ⟶ F :=
  SimplicialPresheaf.Transformation.ofAction
    (P := (F.tensorObject K).presheaf) (Q := F.presheaf) (fun _ ↦ fst _ _)
    (fun x y ↦ by
      rw [SimplicialPresheafDiagram.tensorObject_action, SimplicialPresheafDiagram.tensorAction]
      rfl)

private theorem coherentDiagramTensorProjection_component
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) (K : SSet.{u}) (b : coherentRealization.obj S) :
    SimplicialPresheafDiagram.component (coherentDiagramTensorProjection F K) b = fst _ _ :=
  SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _

/-- Project onto the slice object, forgetting its simplicial parameter. -/
def coherentSliceTensorProjection (P : Over S) (K : SSet.{u}) : (sliceSimplicialTensor S K).obj P ⟶ P :=
  Over.homMk (fst _ _) rfl

private theorem unstraighteningTensorMap_comp_projection
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) (K : SSet.{u}) :
    unstraighteningTensorMap F K ≫ (Un).map (coherentDiagramTensorProjection F K) = coherentSliceTensorProjection ((Un).obj F) K := by
  have h : (universal F K).comp
      (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K (coherentDiagramTensorProjection F K)) =
        SimplicialPresheaf.ParameterizedTransformation.id F.presheaf K := by
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    simp only [SimplicialPresheaf.ParameterizedTransformation.comp,
      SimplicialPresheaf.ParameterizedTransformation.ofTransformation,
      SimplicialPresheaf.ParameterizedTransformation.id, SimplicialPresheafDiagram.component, universal_app]
    change lift (SimplicialPresheafDiagram.component (𝟙 (F.tensorObject K)) x) (snd _ _) ≫
      fst _ _ ≫ SimplicialPresheafDiagram.component (coherentDiagramTensorProjection F K) x = fst _ _
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SimplicialPresheafDiagram.component_id,
      Category.id_comp, coherentDiagramTensorProjection_component]
  apply Over.OverMorphism.ext
  change coherentUnstraighteningParameterizedMap F.presheaf φ (universal F K) ≫
    (coherentUnstraighteningMap φ (coherentDiagramTensorProjection F K)).left = fst _ _
  have e := coherentUnstraighteningParameterizedMap_comp F.presheaf φ (universal F K)
    (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K (coherentDiagramTensorProjection F K))
  rw [h, coherentUnstraighteningParameterizedMap_id,
    coherentUnstraighteningParameterizedMap_ofTransformation, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst] at e
  exact e.symm

/-- The mate compares the literal projections on the diagram and slice tensors. -/
theorem coherentStraighteningTensorMate_comp_projection (P : Over S) (K : SSet.{u}) :
    coherentStraighteningTensorMate P K ≫ coherentDiagramTensorProjection ((St).obj P) K =
      (St).map (coherentSliceTensorProjection P K) := by
  apply ((adj).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, coherentStraighteningTensorMate, Equiv.apply_symm_apply,
    Category.assoc, unstraighteningTensorMap_comp_projection, Adjunction.homEquiv_unit]
  rw [← (Functor.comp_map (St) (Un)), ← (adj).unit.naturality (coherentSliceTensorProjection P K)]
  simp only [Functor.id_map]
  apply Over.OverMorphism.ext
  change (((adj).unit.app P).left ⊗ₘ 𝟙 K) ≫ fst _ _ = fst _ _ ≫ ((adj).unit.app P).left
  exact CartesianMonoidalCategory.tensorHom_fst _ _


private theorem simplexProjection_contravariant (P : Over S) (n : ℕ) :
    contravariantHEquivalences S (coherentSliceTensorProjection P (Δ[n] : SSet.{u})) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let e : P ⟶ (sliceSimplicialTensor S (Δ[0] : SSet.{u})).obj P :=
    Over.homMk (lift (𝟙 P.left) (stdSimplex.isTerminalObj₀.from _)) (by simp)
  have he : IsIso e.left := by
    refine ⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [e]
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hv : rightAnodyneExtensions v := rightAnodyneExtensions_stdSimplex_lastVertex n
  have hProd : rightAnodyneExtensions (P.left ◁ v) :=
    rightAnodyneExtensions_cartesianPushoutProduct hv
      (Functor.PushoutObjObj.ofIsInitialLeft (curriedTensor SSet) (initial.to P.left) v initialIsInitial)
  have hw : contravariantHEquivalences S (e ≫ sliceSimplicialTensorMap (𝟙 P) v) := by
    apply contravariantHEquivalences_of_isRightAnodyne
    apply (isRightAnodyne_iff_rightAnodyneExtensions _).2
    change rightAnodyneExtensions (e.left ≫ (𝟙 P.left ⊗ₘ v))
    rw [id_tensorHom]
    exact rightFibrations.llp.comp_mem _ _ (rightFibrations.llp.of_isIso _) hProd
  have h : (e ≫ sliceSimplicialTensorMap (𝟙 P) v) ≫ coherentSliceTensorProjection P (Δ[n] : SSet.{u}) = 𝟙 P := by
    apply Over.OverMorphism.ext
    change e.left ≫ (𝟙 P.left ⊗ₘ v) ≫ fst _ _ = 𝟙 P.left
    rw [CartesianMonoidalCategory.tensorHom_fst, Category.comp_id]
    exact CartesianMonoidalCategory.lift_fst _ _
  apply contravariantHEquivalences_of_precomp hw
  rw [h]
  exact contravariantHEquivalences_of_rlp_monomorphisms _ (MorphismProperty.of_isIso _ _)

/-- In each standard simplex parameter, the tensor mate is a weak equivalence on
all the original diagram values. -/
theorem coherentStraighteningTensorMate_simplex_weakEquivalence (P : Over S) (n : ℕ) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences _
      (coherentStraighteningTensorMate P (Δ[n] : SSet.{u})) := by
  intro b
  let K := (Δ[n] : SSet.{u})
  let F := (St).obj P
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n))
  let e := lift (𝟙 (F.presheaf.value b)) (stdSimplex.isTerminalObj₀.from _)
  have he : IsIso e := by
    refine ⟨fst _ _, CartesianMonoidalCategory.lift_fst _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext <;> simp [e]
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hv : Mono v := mono_of_mono_fac (stdSimplex.isTerminalObj₀.hom_ext
    (v ≫ stdSimplex.isTerminalObj₀.from K) (𝟙 _))
  have ha := (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences v).2
    ⟨hv, simplicialGeometricWeakEquivalences_stdSimplex v⟩
  let : HomotopicalAlgebra.ModelCategory SSet.{u} := kanQuillenModelCategory
  have hj : HomotopicalAlgebra.WeakEquivalence (F.presheaf.value b ◁ v) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2
      ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences _).1
        (ha.whiskerLeft _)).2
  have hπ : HomotopicalAlgebra.WeakEquivalence (fst (F.presheaf.value b) K) := by
    have h : (e ≫ F.presheaf.value b ◁ v) ≫ fst _ _ = 𝟙 _ := by
      rw [Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
      exact CartesianMonoidalCategory.lift_fst _ _
    apply (HomotopicalAlgebra.weakEquivalence_precomp_iff (e ≫ F.presheaf.value b ◁ v) _).1
    rw [h]
    infer_instance
  have hs := coherentStraightening_projectiveWeakEquivalence _ (simplexProjection_contravariant P n) b
  have hh := congrArg (fun a ↦ SimplicialPresheafDiagram.component a b)
    (coherentStraighteningTensorMate_comp_projection P K)
  rw [SimplicialPresheafDiagram.component_comp, coherentDiagramTensorProjection_component] at hh
  have ht : HomotopicalAlgebra.WeakEquivalence
      (SimplicialPresheafDiagram.component (coherentStraighteningTensorMate P K) b ≫ fst _ _) :=
    (HomotopicalAlgebra.weakEquivalence_iff _).2 (hh ▸ hs)
  exact (HomotopicalAlgebra.weakEquivalence_iff _).1
    ((HomotopicalAlgebra.weakEquivalence_postcomp_iff _ _).1 ht)


private theorem unstraighteningTensorMap_naturality
    (F : SimplicialPresheafDiagram (coherentRealization.obj S)) {K L : SSet.{u}} (k : K ⟶ L) :
    unstraighteningTensorMap F K ≫ (Un).map (SimplicialPresheafDiagram.tensorMap (𝟙 F) k) =
      sliceSimplicialTensorMap (𝟙 ((Un).obj F)) k ≫ unstraighteningTensorMap F L := by
  have he : (universal F K).comp (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K
      (SimplicialPresheafDiagram.tensorMap (𝟙 F) k)) = (universal F L).reparameterize k := by
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    simp only [SimplicialPresheaf.ParameterizedTransformation.comp,
      SimplicialPresheaf.ParameterizedTransformation.ofTransformation,
      SimplicialPresheaf.ParameterizedTransformation.reparameterize, universal_app]
    change lift (SimplicialPresheafDiagram.component (𝟙 (F.tensorObject K)) x) (snd _ _) ≫
      fst _ _ ≫ SimplicialPresheafDiagram.component (SimplicialPresheafDiagram.tensorMap (𝟙 F) k) x =
        F.presheaf.value x ◁ k ≫ SimplicialPresheafDiagram.component (𝟙 (F.tensorObject L)) x
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SimplicialPresheafDiagram.component_id,
      SimplicialPresheafDiagram.component_id, SimplicialPresheafDiagram.tensorMap_component,
      SimplicialPresheafDiagram.component_id, Category.id_comp, id_tensorHom]
    exact (Category.comp_id (F.presheaf.value x ◁ k)).symm
  have h := coherentUnstraighteningParameterizedMap_comp F.presheaf φ (universal F K)
    (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K
      (SimplicialPresheafDiagram.tensorMap (𝟙 F) k))
  rw [he, coherentUnstraighteningParameterizedMap_reparameterize,
    coherentUnstraighteningParameterizedMap_ofTransformation, ← Category.assoc,
    CartesianMonoidalCategory.lift_fst] at h
  apply Over.OverMorphism.ext
  exact h.symm

/-- The literal tensor mate commutes with reparameterization on both tensor models. -/
theorem coherentStraighteningTensorMate_naturality (P : Over S) {K L : SSet.{u}} (k : K ⟶ L) :
    coherentStraighteningTensorMate P K ≫ SimplicialPresheafDiagram.tensorMap (𝟙 ((St).obj P)) k =
      (St).map (sliceSimplicialTensorMap (𝟙 P) k) ≫ coherentStraighteningTensorMate P L := by
  apply ((adj).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, coherentStraighteningTensorMate, Equiv.apply_symm_apply,
    Category.assoc, unstraighteningTensorMap_naturality, ← Category.assoc,
    Adjunction.homEquiv_naturality_left, coherentStraighteningTensorMate, Equiv.apply_symm_apply,
    ← Category.assoc, sliceSimplicialTensorMap_comp, sliceSimplicialTensorMap_comp]
  simp

private abbrev sliceTensorParameter (P : Over S) :=
  Prod.sectR P SSet.{u} ⋙ sliceSimplicialTensorBifunctor S

private def valueTensorMate (P : Over S) (b : coherentRealization.obj S) :
    sliceTensorParameter P ⋙ (St) ⋙ SimplicialPresheafDiagram.valueFunctor b ⟶
      tensorLeft (((St).obj P).presheaf.value b) where
  app K := SimplicialPresheafDiagram.component (coherentStraighteningTensorMate P K) b
  naturality K L k := by
    have h := congrArg (fun m ↦ SimplicialPresheafDiagram.component m b)
      (coherentStraighteningTensorMate_naturality P k)
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.tensorMap_component, SimplicialPresheafDiagram.component_id,
      id_tensorHom] at h
    exact h.symm

private theorem mono_valueTensorParameter (P : Over S) (b : coherentRealization.obj S)
    {K L : SSet.{u}} (k : K ⟶ L) [Mono k] :
    Mono ((sliceTensorParameter P ⋙ (St) ⋙ SimplicialPresheafDiagram.valueFunctor b).map k) := by
  let s := (coherentRealizationObjectsIso.app S).hom b
  have hs : coherentUnstraighteningLabel φ s = b :=
    ConcreteCategory.congr_hom (coherentRealizationObjectsIso.app S).hom_inv_id b
  let f := sliceSimplicialTensorMap (𝟙 P) k
  let : Mono f.left := by
    change Mono (𝟙 P.left ⊗ₘ k)
    rw [id_tensorHom]
    exact (tensorLeft P.left).map_mono k
  let : Mono f := Over.mono_of_mono_left f
  let := preservesMonomorphisms_twoConeStraighteningValueFunctor s
  have h := (coherentStraighteningEvaluationIso s).hom.naturality f
  let hn : Mono ((identityLabelStraightening S ⋙ actualValueFunctor s).map f ≫
      (coherentStraighteningEvaluationIso s).hom.app _) := by
    rw [h]
    infer_instance
  let := hn
  have hm : Mono ((identityLabelStraightening S ⋙ actualValueFunctor s).map f) :=
    mono_of_mono _ ((coherentStraighteningEvaluationIso s).hom.app _)
  change Mono (((St) ⋙ SimplicialPresheafDiagram.valueFunctor
    (coherentUnstraighteningLabel φ s)).map f) at hm
  rw [hs] at hm
  exact hm

/-- The actual tensor mate is a pointwise weak equivalence for every simplicial
parameter. The tests on standard simplices glue along the skeletal filtration. -/
theorem coherentStraighteningTensorMate_weakEquivalence (P : Over S) (K : SSet.{u}) :
    SimplicialPresheafDiagram.projectiveWeakEquivalences _
      (coherentStraighteningTensorMate P K) := by
  intro b
  let : (St).IsLeftAdjoint := (adj).isLeftAdjoint
  let : PreservesColimitsOfSize.{u,u} (sliceTensorParameter P) :=
    preservesColimits_sliceSimplicialTensorParameter P
  let η := valueTensorMate P b
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact (isIso_toKanHomotopyCategory_map_iff_simplex_tests η
    (fun n ↦ mono_valueTensorParameter P b (boundary n).ι)
    (fun _ ↦ inferInstance)).2
    (fun n ↦ isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (coherentStraighteningTensorMate_simplex_weakEquivalence P n b)) K


/-- Under the actual representing bijections, the map on enriched Homs sends
a family of diagram maps to its original family of unstraightened slice maps. -/
theorem coherentUnstraighteningEnrichedHom_parameter
    {F G : SimplicialPresheafDiagram (coherentRealization.obj S)} {K : SSet.{u}}
    (a : SimplicialPresheaf.ParameterizedTransformation F.presheaf G.presheaf K) :
    (sliceSimplicialMappingHomEquiv ((Un).obj F) ((Un).obj G) K)
        (SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫
          coherentUnstraighteningEnrichedHom F.presheaf φ) =
      Over.homMk (coherentUnstraighteningParameterizedMap F.presheaf φ a)
        (coherentUnstraighteningParameterizedMap_over _ _ _) := by
  let m : (sliceSimplicialTensor S K).obj ((Un).obj F) ⟶ (Un).obj G :=
    Over.homMk (coherentUnstraighteningParameterizedMap F.presheaf φ a)
    (coherentUnstraighteningParameterizedMap_over _ _ _)
  let e := sliceSimplicialMappingHomEquiv ((Un).obj F) ((Un).obj G) K
  apply e.symm.injective
  rw [Equiv.symm_apply_apply]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro k
  apply Subtype.ext
  rw [NatTrans.comp_app_apply, SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv_app]
  refine (coherentUnstraighteningEnrichedHom_app_val F.presheaf φ d
    (a.reparameterize (SSet.yonedaEquiv.symm k))).trans ?_
  rw [coherentUnstraighteningParameterizedMap_reparameterize]
  let b := (sectionSpaceHomEquiv ((Un).obj G).hom ((Un).obj F).hom K).symm
    (sliceSimplicialTensorHomEquiv ((Un).obj F) ((Un).obj G) K m)
  have hb : (sectionSpaceHomEquiv ((Un).obj G).hom ((Un).obj F).hom K b).val = m.left :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  change _ = (sectionSpaceHomEquiv ((Un).obj G).hom ((Un).obj F).hom (stdSimplex.obj d.unop)
    (SSet.yonedaEquiv.symm (b.app d k))).val
  rw [← SSet.yonedaEquiv_symm_comp, sectionSpaceHomEquiv_comp_parameter, hb]
  rfl


/-- The actual map on enriched Homs agrees with the ordinary adjunction
applied after precomposition by the literal tensor mate. -/
theorem coherentUnstraighteningEnrichedHom_tensorMate
    {F G : SimplicialPresheafDiagram (coherentRealization.obj S)} {K : SSet.{u}}
    (f : F.tensorObject K ⟶ G) :
    let c := (adj).counit.app F
    let m := (sliceSimplicialMappingHomEquiv ((Un).obj F) ((Un).obj G) K)
      (SimplicialPresheafDiagram.tensorMappingHomEquiv F G K f ≫
        coherentUnstraighteningEnrichedHom F.presheaf φ)
    ((adj).homEquiv _ _).symm m =
      coherentStraighteningTensorMate ((Un).obj F) K ≫
        SimplicialPresheafDiagram.tensorMap c (𝟙 K) ≫ f := by
  dsimp only
  let P := (Un).obj F
  let R := (St).obj P
  let c := (adj).counit.app F
  let k := SimplicialPresheafDiagram.tensorMap c (𝟙 K) ≫ f
  let a := SimplicialPresheafDiagram.tensorHomParameterizedEquiv F G K f
  let t := SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K c
  have hU : (universal R K).comp
      (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K k) = t.comp a := by
    apply SimplicialPresheaf.ParameterizedTransformation.ext
    funext x
    simp only [SimplicialPresheaf.ParameterizedTransformation.comp,
      SimplicialPresheaf.ParameterizedTransformation.ofTransformation, universal_app]
    change lift (SimplicialPresheafDiagram.component (𝟙 (R.tensorObject K)) x) (snd _ _) ≫
      fst _ _ ≫ SimplicialPresheafDiagram.component k x =
      lift (fst _ _ ≫ SimplicialPresheafDiagram.component c x) (snd _ _) ≫
        SimplicialPresheafDiagram.component f x
    rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, SimplicialPresheafDiagram.component_id,
      Category.id_comp, SimplicialPresheafDiagram.component_comp,
      SimplicialPresheafDiagram.tensorMap_component]
    congr 1
  have hComp := coherentUnstraighteningParameterizedMap_comp R.presheaf φ (universal R K)
    (SimplicialPresheaf.ParameterizedTransformation.ofTransformation _ K k)
  rw [hU, coherentUnstraighteningParameterizedMap_comp R.presheaf φ t a] at hComp
  have hc : coherentUnstraighteningParameterizedMap R.presheaf φ t =
      fst _ _ ≫ (coherentUnstraighteningMap φ c).left :=
    coherentUnstraighteningParameterizedMap_ofTransformation R.presheaf φ K c
  rw [hc,
    coherentUnstraighteningParameterizedMap_ofTransformation, ← Category.assoc
      (lift (coherentUnstraighteningParameterizedMap R.presheaf φ (universal R K)) (snd _ _)),
    CartesianMonoidalCategory.lift_fst] at hComp
  have he : unstraighteningTensorMap R K ≫ (Un).map k =
      sliceSimplicialTensorMap ((Un).map c) (𝟙 K) ≫
        Over.homMk (coherentUnstraighteningParameterizedMap F.presheaf φ a)
          (coherentUnstraighteningParameterizedMap_over _ _ _) := by
    apply Over.OverMorphism.ext
    change coherentUnstraighteningParameterizedMap R.presheaf φ (universal R K) ≫
      (coherentUnstraighteningMap φ k).left = ((_ ⊗ₘ 𝟙 K) ≫ coherentUnstraighteningParameterizedMap F.presheaf φ a)
    rw [← hComp]
    congr 1
  change ((adj).homEquiv _ _).symm
      (sliceSimplicialMappingHomEquiv P ((Un).obj G) K
        (SimplicialPresheaf.ParameterizedTransformation.mappingHomEquiv a ≫
          coherentUnstraighteningEnrichedHom F.presheaf φ)) =
    coherentStraighteningTensorMate P K ≫ k
  rw [coherentUnstraighteningEnrichedHom_parameter, coherentStraighteningTensorMate,
    ← Adjunction.homEquiv_naturality_right_symm, Category.assoc, he, ← Category.assoc,
    sliceSimplicialTensorMap_comp, Category.id_comp]
  have htri := (adj).right_triangle_components F
  change (adj).unit.app P ≫ (Un).map c = 𝟙 P at htri
  rw [htri]
  congr 1

end

end HigherToposTheory
