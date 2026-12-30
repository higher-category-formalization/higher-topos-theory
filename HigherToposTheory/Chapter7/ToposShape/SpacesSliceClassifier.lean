module

public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter6.PresheafLeftExactness
import HigherToposTheory.Chapter6.ToposSectionProperties
import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.UniversalColimitsClassification

/-!
# The original slice classifier of spaces

The Cartesian fibration given by target evaluation on arrows in spaces is
classified by a functor to `LTop`. Its transition over a morphism of spaces
is the actual pullback functor on slices.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The lifted ∞-category of spaces on which the slice classifier is defined. -/
abbrev sliceClassifierSpaces := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}

private abbrev L := SSet.uliftFunctor.{u + 2, u + 1}

private def liftSpaceEdge (e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
    (Δ[1] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} :=
  (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map e

private theorem liftSpaceEdge_surjective : Function.Surjective (liftSpaceEdge.{u}) := by
  intro e
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let i := uliftStdIso.{u + 1, u + 2} ⦋1⦌
  refine ⟨ff.preimage (i.hom ≫ e), ?_⟩
  exact congrArg (i.inv ≫ ·) (ff.map_preimage _) |>.trans (i.inv_hom_id_assoc e)

set_option backward.isDefEq.respectTransparency false in
private def liftedTargetFiberIso (K : spaces.{u} _⦋0⦌) :
    L.obj (fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) ≅
      pullback (L.map (targetEval spaces.{u}))
        (SSet.const (ULift.up K) : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u}) := by
  let a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
  have h : (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ L.map a = SSet.const (ULift.up K) := by
    apply SSet.yonedaEquiv.injective
    rfl
  exact uliftFiberIso (targetEval spaces.{u}) a ≪≫
    eqToIso (congrArg
      (fun b : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} ↦
        pullback (L.map (targetEval spaces.{u})) b) h)

private theorem has_oppositeOfClassifier {T : SSet.{u + 2}}
    (χ : T ⟶ ambientOppositeCatInfinity.{u + 1}) :
    ∃ ξ : T.op ⟶ largeCatInfinity.{u}, oppositeOfClassifier ξ = χ := by
  refine ⟨opFunctor.map (χ ≫ catInfinity.oppositeIso.inv) ≫
    opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}, ?_⟩
  rw [oppositeOfClassifier, opFunctor.map_comp, ← Category.assoc]
  have h : opFunctorCompOpFunctorIso.inv.app T ≫
      opFunctor.map (opFunctor.map (χ ≫ catInfinity.oppositeIso.inv)) ≫
      opFunctor.map (opFunctorCompOpFunctorIso.hom.app catInfinity.{u + 1}) =
      χ ≫ catInfinity.oppositeIso.inv := by
    ext d x
    rfl
  rw [← Category.assoc, Category.assoc (opFunctorCompOpFunctorIso.inv.app T), h,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem exists_lifted_opEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u}.op) :
    ∃ a : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}, opEdgeMap (liftSpaceEdge a) = e := by
  let T := sliceClassifierSpaces.{u}
  obtain ⟨a, ha⟩ := liftSpaceEdge_surjective (opEdgeMap e ≫ opFunctorCompOpFunctorIso.hom.app T)
  refine ⟨a, ?_⟩
  rw [ha, opEdgeMap_comp]
  have h : opFunctor.map (opFunctorCompOpFunctorIso.hom.app T) =
      opFunctorCompOpFunctorIso.hom.app T.op := by
    ext d x
    rfl
  rw [h, opEdgeMap_opEdgeMap_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem equivalent_to_strictFiberPullback
    (e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    {g : fixedTargetArrowFiber (edgeEndpointPoint e 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint e 0)}
    (hg : (arrowPullbackCorrespondence e).IsAssociatedRight g)
    {f : simplicialOvercategory (edgeEndpointPoint e 1) ⟶
      simplicialOvercategory (edgeEndpointPoint e 0)}
    (hf : (slicePullbackCorrespondence e).IsAssociatedRight f) : AreEquivalentFunctors f g := by
  let M := arrowPullbackCorrespondence e
  let i (j : Fin 2) := overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e j)
  have hi (j : Fin 2) : categoricalEquivalences (i j) :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber _
  have hp : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback (targetEval spaces.{u}) e)
    (isCartesianFibration_targetEval isInfinityTopos_spaces.{u})
  let : (fixedTargetArrowFiber (edgeEndpointPoint e 0)).Quasicategory :=
    (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces.{u} (edgeVertex e 0)).quasicategory
  have hf' : (M.rechart (i 0) (i 1) (hi 0) (hi 1)).IsAssociatedRight f := by
    exact hf
  exact ⟨i 1, i 0, hi 1, hi 0, M.areHomotopic_rechart_right hp (hi 0) (hi 1) hg hf'⟩

set_option backward.isDefEq.respectTransparency false in
private theorem equiv_lift_to_classifiedFunctor
    {ξ : sliceClassifierSpaces.{u}.op ⟶ largeCatInfinity.{u}}
    (hξ : ClassifiesCartesianFibration (targetEval spaces.{u}) (oppositeOfClassifier ξ))
    (e : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    {g : fixedTargetArrowFiber (edgeEndpointPoint e 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint e 0)}
    (hg : (arrowPullbackCorrespondence e).IsAssociatedRight g)
    {C D : SmallQuasicategory.{u + 1}} {F : C.1 ⟶ D.1}
    (hF : opEdgeMap (liftSpaceEdge e) ≫ ξ = catInfinityEdgeOf F) :
    AreEquivalentFunctors (L.map g) (L.map F) := by
  have hg' := ulift_isAssociatedRight e g hg
  let φ (j : Fin 2) : L.obj (fixedTargetArrowFiber (edgeEndpointPoint e j)) ≅
      pullback (L.map (targetEval spaces.{u})) (edgeEndpointPoint (liftSpaceEdge e) j) :=
    uliftFiberIso (targetEval spaces.{u}) (edgeEndpointPoint e j) ≪≫
      eqToIso (congrArg (fun t ↦ pullback (L.map (targetEval spaces.{u})) t)
        (ulift_edgeEndpointPoint e j))
  change (IntervalCorrespondence.ofEdge (L.map (targetEval spaces.{u})) (liftSpaceEdge e)).IsAssociatedRight
    ((φ 1).inv ≫ L.map g ≫ (φ 0).hom) at hg'
  have h := hξ.classifiesLarge.areEquivalentFunctors_edge (liftSpaceEdge e) hg' hF
  apply AreEquivalentFunctors.trans _ h
  apply AreEquivalentFunctors.of_iso (φ 1) (φ 0)
  rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A classifier for the original target-evaluation fibration of spaces factors through
`LTop` on its entire simplicial indexing category. -/
theorem exists_spacesSliceLTopClassifier :
    ∃ ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}),
      ClassifiesCartesianFibration (targetEval spaces.{u})
        (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)) := by
  have hS := isInfinityTopos_spaces.{u}
  obtain ⟨χ, hχ⟩ := exists_classifiesCartesianFibration_arrowTarget hS.admitsFiniteColimits_op
  obtain ⟨ξ, hξ⟩ := has_oppositeOfClassifier χ
  have hξ' : ClassifiesCartesianFibration (targetEval spaces.{u}) (oppositeOfClassifier ξ) :=
    hξ.symm ▸ hχ
  have hfactor : FactorsThroughSubcategory ξ LTop.{u} := (factorsThrough_LTop_iff_edge ξ).2 (by
    intro e
    obtain ⟨a, rfl⟩ := exists_lifted_opEdge e
    obtain ⟨C, D, F, hF⟩ : ∃ (C D : SmallQuasicategory.{u + 1}) (F : C.1 ⟶ D.1),
        opEdgeMap (liftSpaceEdge a) ≫ ξ = catInfinityEdgeOf F := ⟨_, _, exists_eq_catInfinityEdgeOf _ rfl rfl⟩
    obtain ⟨g, hg⟩ := exists_arrowPullbackFunctor (isCartesianFibration_targetEval hS) a
    obtain ⟨f, hf⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hS) a
    have hEq := equiv_lift_to_classifiedFunctor hξ' a hg hF
    have hg₁ := isInfinityTopos_targetEvalFiber hS (edgeVertex a 1)
    have hg₀ := isInfinityTopos_targetEvalFiber hS (edgeVertex a 0)
    let : C.1.Quasicategory := C.2
    let : D.1.Quasicategory := D.2
    let : (fixedTargetArrowFiber (edgeEndpointPoint a 1)).Quasicategory := hg₁.quasicategory
    let : (fixedTargetArrowFiber (edgeEndpointPoint a 0)).Quasicategory := hg₀.quasicategory
    let : (simplicialOvercategory (edgeEndpointPoint a 1)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (edgeEndpointPoint a 0)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff _).2 C.2
    let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff _).2 D.2
    let : (L.obj (fixedTargetArrowFiber (edgeEndpointPoint a 1))).Quasicategory :=
      (quasicategory_ulift_iff _).2 hg₁.quasicategory
    let : (L.obj (fixedTargetArrowFiber (edgeEndpointPoint a 0))).Quasicategory :=
      (quasicategory_ulift_iff _).2 hg₀.quasicategory
    obtain ⟨i, j, hi, hj, _⟩ := id hEq
    have hC : IsInfinityTopos.{u, u + 1} C.1 :=
      (isInfinityTopos_ulift_iff _).1 ((isInfinityTopos_ulift_iff _).2 hg₁ |>.of_categoricalEquivalences hi)
    have hD : IsInfinityTopos.{u, u + 1} D.1 :=
      (isInfinityTopos_ulift_iff _).1 ((isInfinityTopos_ulift_iff _).2 hg₀ |>.of_categoricalEquivalences hj)
    have hfg := equivalent_to_strictFiberPullback a hg hf
    have hfInv := isInverseImageFunctor_slicePullback hS a hf
    rw [hF, mem_LTop_catInfinityEdgeOf_iff]
    refine ⟨hC, hD, ?_, ?_⟩
    · exact (preservesSmallColimits_ulift_iff.{u, u + 1} F).1
        (hEq.preservesSmallColimits_iff.{u}.1
          ((preservesSmallColimits_ulift_iff.{u, u + 1} g).2
            (hfg.preservesSmallColimits_iff.{u}.1 hfInv.1)))
    · have hlex := (isLeftExact_ulift_iff F).1
        (hEq.isLeftExact_iff.1 ((isLeftExact_ulift_iff g).2 (hfg.isLeftExact_iff.1 hfInv.2)))
      exact (isLeftExact_iff_preservesFiniteLimits hC.exists_finiteLimitDiagram F).1 hlex)
  obtain ⟨ψ, hψ⟩ := hfactor
  exact ⟨ψ, hψ.symm ▸ hξ'⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The topos at each vertex of a classifier of the original target-evaluation
fibration is categorically equivalent to the actual slice over that space. -/
theorem exists_categoricalEquivalence_spacesSliceClassifierVertex
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (hψ : ClassifiesCartesianFibration (targetEval spaces.{u})
      (oppositeOfClassifier (ψ ≫ LTop.{u}.ι)))
    (K : spaces.{u} _⦋0⦌) :
    ∃ f : vertexCarrier (ψ.app (op ⦋0⦌) (opObjEquiv.symm (ULift.up K))).1 ⟶
        simplicialOvercategory (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}),
      categoricalEquivalences f := by
  let ξ := ψ ≫ LTop.{u}.ι
  let p := targetEval spaces.{u}
  let v : sliceClassifierSpaces.{u} _⦋0⦌ := ULift.up K
  let b : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const v
  let a : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
  let w := ψ.app (op ⦋0⦌) (opObjEquiv.symm v)
  have hw : ambientOppositeVertex (b ≫ oppositeOfClassifier ξ) =
      catInfinity.vertexEquiv w.1 := by
    have hpt : SSet.yonedaEquiv (b ≫ oppositeOfClassifier ξ) =
        catInfinity.oppositeIso.hom.app (op ⦋0⦌) (opObjEquiv.symm w.1) := by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    change (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (b ≫ oppositeOfClassifier ξ))).unop = _
    rw [hpt, catInfinity.oppositeIso_vertex]
  obtain ⟨F, hF⟩ := hψ.classifiesLarge.exists_fiber_equivalence b
  let i : L.obj (pullback p a) ≅ pullback (L.map p) b :=
    liftedTargetFiberIso K
  have hdom : (ambientOppositeVertex (b ≫ oppositeOfClassifier ξ)).1 =
      vertexCarrier w.1 := congrArg Subtype.val hw
  let F' : L.obj (vertexCarrier w.1) ⟶ L.obj (pullback p a) :=
    eqToHom (congrArg L.obj hdom.symm) ≫ F ≫ i.inv
  have hF' : categoricalEquivalences F' := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hF.categoricalEquivalences
      (categoricalEquivalences.of_isIso _))
  let ff := fullyFaithfulSSetULift.{u + 1, u + 2}
  let f := ff.preimage F'
  have hf : categoricalEquivalences f := (categoricalEquivalences_uliftFunctor_map_iff _).1
    (by rw [ff.map_preimage]; exact hF')
  obtain ⟨j, hj₁, hj₂⟩ := (categoricalEquivalences_iff_exists_inverse
    (overcategoryToFixedTargetArrowFiber a)).1
    (categoricalEquivalences_targetEvalFiber_comparison isInfinityTopos_spaces.{u} K)
  refine ⟨f ≫ j, categoricalEquivalences.comp_mem _ _ hf ?_⟩
  exact (categoricalEquivalences_iff_exists_inverse j).2
    ⟨overcategoryToFixedTargetArrowFiber a, hj₂, hj₁⟩

end

end HigherToposTheory.ToposShape
