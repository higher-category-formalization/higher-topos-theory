module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ReplacementComponents
public import HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ReplacementComponents
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverZeroTensor
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter6.PullbackStableSaturationRepresentedComponents
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.KanQuillenCriterion

/-! The fixed native mate reads the original replacement class on its displayed radial legs. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisDegreeZero

open HoyoisLocalizedComparison HypercoverIndex
open HypercoverZeroTensor (originalCoefficient originalReplacement originalUnit)
open LocalModelStructure HypercoverFiniteRefinement PullbackStableSaturation

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] kanQuillenModelCategory

noncomputable section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

/-- The unchanged chosen mate used by the original comparison. -/
public def originalFullComparison :
    Edge (originalComparisonSource (J := J) (X := X) K) (replacementSpaceVertex X M dM K) :=
  fullColimitComparison M dM hMcof hMw K

private theorem replacementComponents_raw
    (p : (simplicialPresheafMappingSpace (representableSSet X) (originalReplacement M dM K.obj)) _⦋0⦌) :
    replacementComponents X M dM K (mapπ₀ (rawReplacementToLarge (X := X) M dM K)
      (π₀.mk (ULift.up p))) = π₀.mk p := by
  let U := simplicialPresheafMappingSpace (representableSSet X) (originalReplacement M dM K.obj)
  let A := augmentationValue (localCoefficient M dM K.obj) X
  let i := liftedSpaceValueIso A
  let z := (exInfinityUnit.app U).app (op ⦋0⦌) p
  have hi : (π₀Functor.mapIso i).toEquiv
      (mapπ₀ i.inv (π₀.mk (ULift.up z))) = π₀.mk (ULift.up z) := by
    change mapπ₀ i.hom (mapπ₀ i.inv (π₀.mk (ULift.up z))) = _
    rw [← mapπ₀_comp_apply, i.inv_hom_id, mapπ₀_mk]
    rfl
  change replacementComponents X M dM K
    (mapπ₀ ((SSet.uliftFunctor.{u + 1, u}).map (exInfinityUnit.app U) ≫ i.inv)
      (π₀.mk (ULift.up p))) = _
  rw [mapπ₀_comp_apply, mapπ₀_mk]
  change replacementComponents X M dM K (mapπ₀ i.inv (π₀.mk (ULift.up z))) = _
  unfold replacementComponents
  simp only [Equiv.trans_apply]
  have hw : Function.Bijective (mapπ₀ (exInfinityUnit.app U)) :=
    (isIso_iff_bijective (π₀Functor.map (exInfinityUnit.app U))).1
      (simplicialGeometricWeakEquivalences_invertedBy_components _
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit U)))
  change (Equiv.ofBijective (mapπ₀ (exInfinityUnit.app U)) hw).symm
    ((uliftComponentEquiv A.obj).symm
      ((π₀Functor.mapIso i).toEquiv (mapπ₀ i.inv (π₀.mk (ULift.up z))))) = _
  rw [hi]
  change (Equiv.ofBijective (mapπ₀ (exInfinityUnit.app U)) _).symm (π₀.mk z) = _
  rw [← mapπ₀_mk]
  exact (Equiv.ofBijective (mapπ₀ (exInfinityUnit.app U)) hw).symm_apply_apply (π₀.mk p)

include hMcof hMw in
private theorem originalMate_stageReplacement (a : Index (ObjectClass.split J X))
    (v : a.obj.left ⟶ originalCoefficient K.obj) :
    let c := mapπ₀ (spacesHom (originalComponentLeg K a)).hom
      (π₀.mk (originalComparisonStagePoint K a v))
    mapπ₀ (simplicialPresheafMappingPrecomp (originalReplacement M dM K.obj) a.obj.hom)
        (replacementComponents X M dM K (mapπ₀ (spacesHom (originalFullComparison M hMcof hMw dM K)).hom c)) =
      π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (v ≫ originalUnit M dM K.obj)) := by
  dsimp only
  let c := mapπ₀ (spacesHom (originalComponentLeg K a)).hom (π₀.mk (originalComparisonStagePoint K a v))
  let z := mapπ₀ (spacesHom (originalFullComparison M hMcof hMw dM K)).hom c
  obtain ⟨p, hp⟩ := π₀.mk_surjective (replacementComponents X M dM K z)
  have hz : z = mapπ₀ (rawReplacementToLarge (X := X) M dM K) (π₀.mk (ULift.up p)) :=
    (replacementComponents X M dM K).injective (hp.symm.trans (replacementComponents_raw M dM K p).symm)
  have ht := ConcreteCategory.congr_hom
    (congrArg spacesπ₀.map (originalComparison_stageTriangle M hMcof hMw dM K a))
    (π₀.mk (originalComparisonStagePoint K a v))
  simp only [Functor.map_comp, spacesπ₀_map_homMk, types_comp_apply] at ht
  change mapπ₀ (spacesHom (originalStageAugmentation M dM K a)).hom z =
    mapπ₀ (spacesHom (originalStageCoefficient M dM K a)).hom
      (π₀.mk (originalComparisonStagePoint K a v)) at ht
  rw [hz, ← mapπ₀_comp_apply, originalStageAugmentation_raw, mapπ₀_comp_apply, mapπ₀_mk] at ht
  change mapπ₀ (rawLocalStage M dM K a) (π₀.mk (ULift.up
      ((simplicialPresheafMappingPrecomp (originalReplacement M dM K.obj) a.obj.hom).app (op ⦋0⦌) p))) = _ at ht
  have hm := mapπ₀_mk (rawToStage (largeStrictDiagram_stage K a))
    (ULift.up (simplicialPresheafMappingVertexEquiv a.obj.left (originalCoefficient K.obj) v))
  change mapπ₀ _ _ = π₀.mk (originalComparisonStagePoint K a v) at hm
  rw [← hm, ← mapπ₀_comp_apply, originalStageCoefficient_raw, mapπ₀_comp_apply, mapπ₀_mk] at ht
  have hv :
      (simplicialPresheafMappingPostcomp a.obj.left (originalUnit M dM K.obj)).app (op ⦋0⦌)
          (simplicialPresheafMappingVertexEquiv _ _ v) =
        simplicialPresheafMappingVertexEquiv _ _ (v ≫ originalUnit M dM K.obj) := by
    change (presheafTensorFst _ Δ[0] ≫ v) ≫ _ = presheafTensorFst _ Δ[0] ≫ _
    exact Category.assoc _ _ _
  change _ = mapπ₀ (rawLocalStage M dM K a) (π₀.mk (ULift.up
    ((simplicialPresheafMappingPostcomp a.obj.left (originalUnit M dM K.obj)).app (op ⦋0⦌)
      (simplicialPresheafMappingVertexEquiv _ _ v)))) at ht
  rw [hv] at ht
  let T := simplicialPresheafMappingSpace a.obj.left (originalReplacement M dM K.obj)
  have hη : Function.Injective (mapπ₀ (rawLocalStage M dM K a)) := by
    refine ((isIso_iff_bijective (π₀Functor.map _)).1 ?_).1
    apply simplicialGeometricWeakEquivalences_invertedBy_components
    refine simplicialGeometricWeakEquivalences.comp_mem _ _ ?_ ?_
    · exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit T))
    · let _ : IsIso (kanLiftChart (largeLocalDiagram_stage M dM K a)) := by
        unfold kanLiftChart
        infer_instance
      exact simplicialGeometricWeakEquivalences.of_isIso _
  change mapπ₀ _ (replacementComponents X M dM K z) = _
  rw [← hp, mapπ₀_mk]
  exact (uliftComponentEquiv T).injective (hη ht)

include hMcof hMw in
/-- The original endpoint triangle reads the replacement unit at every
literal stage. The chosen mate computes the displayed legs directly. -/
public theorem originalEndpoint_stageComponents {B : KanCat.{u + 1}}
    {b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan B)}
    (triangle : Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e)
    (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ originalCoefficient K.obj) :
    let c := mapπ₀ (spacesHom (originalComponentLeg K a)).hom
      (π₀.mk (originalComparisonStagePoint K a v))
    let y := globalSectionsReplacementComponents X M dM K b hb (mapπ₀ (spacesHom e).hom c)
    mapπ₀ (simplicialPresheafMappingPrecomp (originalReplacement M dM K.obj) a.obj.hom) y =
      π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (v ≫ originalUnit M dM K.obj)) := by
  dsimp only
  let c := mapπ₀ (spacesHom (originalComponentLeg K a)).hom
    (π₀.mk (originalComparisonStagePoint K a v))
  have he := ConcreteCategory.congr_hom
    (congrArg spacesπ₀.map (HomotopyCategory.homMk_comp_homMk triangle)) c
  simp only [Functor.map_comp, spacesπ₀_map_homMk, types_comp_apply] at he
  change mapπ₀ _ (globalSectionsReplacementComponents X M dM K b hb (mapπ₀ (spacesHom e).hom c)) = _
  rw [← he, globalSectionsReplacementComponents_comp]
  exact originalMate_stageReplacement M hMcof hMw dM K a v

include hMcof hMw in
/-- Compatibility with the degree-zero consumer that allows a common
apex change. For the canonical displayed mate the identity suffices. -/
public theorem exists_originalEndpoint_stageComponents {B : KanCat.{u + 1}}
    {b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan B)}
    (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge))
    {e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan B)}
    (triangle : Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e) :
    ∃ r : Edge (originalComparisonSource (J := J) (X := X) K) (originalComparisonSource (J := J) (X := X) K),
      IsIso (homMk r) ∧
      ∀ (a : Index (ObjectClass.split J X)) (v : a.obj.left ⟶ originalCoefficient K.obj),
        let c := mapπ₀ (spacesHom (originalComponentLeg K a)).hom
          (π₀.mk (originalComparisonStagePoint K a v))
        let y := globalSectionsReplacementComponents X M dM K b hb
          (mapπ₀ (spacesHom e).hom (mapπ₀ (spacesHom r).hom c))
        mapπ₀ (simplicialPresheafMappingPrecomp (originalReplacement M dM K.obj) a.obj.hom) y =
          π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (v ≫ originalUnit M dM K.obj)) := by
  refine ⟨Edge.id _, ?_, fun a v => ?_⟩
  · rw [HomotopyCategory.homMk_id]
    infer_instance
  · dsimp only
    let x := originalComparisonSource (J := J) (X := X) K
    have hi (c : π₀ (spaces.vertexEquiv x).obj) :
        mapπ₀ (spacesHom (Edge.id x)).hom c = c := by
      rw [← spacesπ₀_map_homMk, HomotopyCategory.homMk_id]
      exact ConcreteCategory.congr_hom (spacesπ₀.map_id (HomotopyCategory.mk x)) c
    rw [hi]
    exact originalEndpoint_stageComponents M hMcof hMw dM K hb triangle a v

section NamedEndpoint

set_option maxHeartbeats 2000000

open StrictHypercoverMapping (Sheaves Hypersheaves hypercompleteVertex namedGlobalSections)
open LocalModelStructure

/-- The supplied named endpoint equivalence gives a comparison out of the
chosen strict colimit and reads the literal unit on each original stage. -/
public theorem exists_namedOriginalEndpoint_stageComponents (hX : IsTerminal X)
    (F : bifibrantNerve M ⟶ Hypersheaves J)
    (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
    (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
    (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let Y := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    ∀ (hY : Y.KanComplex)
      (b : Edge (liftedAugmentationValue M dM (X := X) K) (spaces.ofKan ⟨Y, hY⟩))
      (hb : IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge)),
      ∃ e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan ⟨Y, hY⟩),
        Nonempty (Edge.CompStruct (originalFullComparison M hMcof hMw dM K) b e) ∧
        ∀ (U : Index (ObjectClass.split J X)) (v : U.obj.left ⟶ originalCoefficient K.obj),
          let c := mapπ₀ (spacesHom (originalComponentLeg K U)).hom
            (π₀.mk (originalComparisonStagePoint K U v))
          let y := globalSectionsReplacementComponents X M dM K b hb (mapπ₀ (spacesHom e).hom c)
          mapπ₀ (simplicialPresheafMappingPrecomp (originalReplacement M dM K.obj) U.obj.hom) y =
            π₀.mk (simplicialPresheafMappingVertexEquiv _ _ (v ≫ originalUnit M dM K.obj)) := by
  dsimp only
  intro hY b hb
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    (homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b)
  obtain ⟨triangle⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq he.symm
  exact ⟨e, ⟨triangle⟩, originalEndpoint_stageComponents M hMcof hMw dM K hb triangle⟩

end NamedEndpoint

end

end HigherToposTheory.HoyoisDegreeZero
