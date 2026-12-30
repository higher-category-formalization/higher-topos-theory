module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import HigherToposTheory.Chapter5.LimitConeLegEvaluations
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import all HigherToposTheory.Chapter6.ToposFibrations

/-!
HTT 6.3.5.13 (b″), pp. 625–626. Identify the apex of the inverse-image
limit with Cartesian sections of the given fibration. The terminal shift
convention follows Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification

/-- The limit comparison for the original fibration, with the apex lifted
to the universe of the total space. -/
private theorem apexSections
    (pbar : simplicialRightCone Base.{u + 2} ⟶ catInfinity.{u + 1}.op)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram pbar))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q
      ((simplicialRightConeDiagram.app Base ≫ pbar) ≫ catInfinity.oppositeIso.hom)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (pbar.app (op ⦋0⦌) (simplicialRightConeVertex Base)))) ⟶
      (cartesianSections q : SSet.{u + 2}), categoricalEquivalences f := by
  let p := simplicialRightConeDiagram.app Base ≫ pbar
  let N := MarkedSSetOver.mk (MarkedSSet.natural q hq.1) q
  obtain ⟨_, e, he⟩ := hclass
  have hc : CartesianFibrationClassifiedBy N p :=
    cartesianFibrationClassifiedBy_of_isCartesianEquivalence (p := p) e he
  obtain ⟨f, hf⟩ := exists_categoricalEquivalence_limit_cartesianSections p N
    (MarkedSSet.rlp_markedAnodyne_naturalHom hq.1) hc pbar rfl hlim
  let i := cartesianSectionsIsoFlatMapOver q hq.1
  exact ⟨f ≫ i.inv, categoricalEquivalences.comp_mem _ _ hf
    (categoricalEquivalences.of_isIso i.inv)⟩

open HigherToposTheory.ProperGeometricMorphisms

private noncomputable abbrev inverseImageCone
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :
    simplicialRightCone Base.{u + 2} ⟶ catInfinity.{u + 1}.op :=
  augmentedSimplicialObjectConeEquiv _ V ≫ rTopToLTopOp ≫ LTop.op.ι

/-- For the supplied realization, use its own augmentation vertex and
the same classifier as the shifted section construction. -/
private theorem realizationApexSections
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V)
    (hlim : IsLimitDiagram (oppositeCoconeDiagram (inverseImageCone V)))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv
        (opObjEquiv (SSet.yonedaEquiv (V.augmentationVertex ≫ rTopToLTopOp ≫ LTop.op.ι)))) ⟶
      (cartesianSections q : SSet.{u + 2}), categoricalEquivalences f := by
  have hr : (simplicialRightConeDiagram.app Base ≫ inverseImageCone V) ≫
      catInfinity.oppositeIso.hom = inverseImages X := by
    change (simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv _ V ≫
      rTopToLTopOp ≫ LTop.op.ι) ≫ _ = _
    rw [augmentedSimplicialObjectConeEquiv_inl_assoc, hV.1]
    rfl
  have hv : simplicialRightConePoint.app Base ≫ inverseImageCone V =
      V.augmentationVertex ≫ rTopToLTopOp ≫ LTop.op.ι :=
    augmentedSimplicialObjectConeEquiv_inr_assoc V _
  rw [← hv, SSet.yonedaEquiv_comp]
  exact apexSections (inverseImageCone V) hlim q hq (hr.symm ▸ hclass)

private abbrev zeroVertex : Base.{u + 2} _⦋0⦌ :=
  opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem zeroIndexLeg :
    SSet.yonedaEquiv (simplicialLeftConeLeg (opObjEquiv.symm zeroVertex.{u}) ≫
      oppositeCoconeDiagram simplicialObjectAugmentationIso.hom) =
      opObjEquiv.symm (SSet.yonedaEquiv augmentedSimplicialObjectAugmentation) := by
  let j := simplicialObjectAugmentationIso.{u + 2}.hom
  let k := opObjEquiv.symm zeroVertex.{u}
  let a := opObjEquiv (SSet.yonedaEquiv (simplicialLeftConeLeg k ≫ oppositeCoconeDiagram j))
  have hs : augmentedSimplicialObjectIndex.δ 1 a = augmentedSimplexVertex 0 := by
    unfold a
    rw [δ_opObjEquiv, show Fin.rev (1 : Fin 2) = 0 from rfl,
      ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, simplicialLeftConeLeg_target,
      Category.assoc, SSet.const_comp, SSet.yonedaEquiv_const]
    change opObjEquiv ((simplicialJoinInr _ _ ≫ oppositeCoconeDiagram j).app _ k) = _
    rw [oppositeCoconeDiagram_restrict, show simplicialJoinInl _ _ ≫ j =
      simplicialObjectAugmentationInclusion from simplicialObjectAugmentationIso_inl]
    let V : AugmentedSimplicialObjectIn augmentedSimplicialObjectIndex.{u + 2} := 𝟙 _
    have h := V.forget.yonedaEquiv_degree 0
    rw [V.forget_degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    rw [V.forget_eq] at h
    exact h.symm
  have ht : augmentedSimplicialObjectIndex.δ 0 a = augmentedEmptyVertex := by
    unfold a
    rw [δ_opObjEquiv, show Fin.rev (0 : Fin 2) = 1 from rfl,
      ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, simplicialLeftConeLeg_source,
      SSet.yonedaEquiv_comp]
    change opObjEquiv ((oppositeCoconeDiagram j).app _ (simplicialLeftConeVertex Base.{u + 2}.op)) = _
    refine (congrArg opObjEquiv (LocalEquivalences.oppositeCocone_apex (K := Base) j)).trans ?_
    rw [Equiv.apply_symm_apply]
    change j.app _ (SSet.yonedaEquiv (simplicialJoinInr _ _)) = _
    rw [← SSet.yonedaEquiv_comp, show simplicialJoinInr _ _ ≫ j =
      simplicialObjectAugmentationPoint from simplicialObjectAugmentationIso_inr,
      simplicialObjectAugmentationPoint, SSet.yonedaEquiv_const]
    rfl
  apply opObjEquiv.injective
  rw [Equiv.apply_symm_apply, augmentedSimplicialObjectAugmentation, Equiv.apply_symm_apply]
  have h₀ : a.obj 0 = augmentationEdge.obj 0 := congrArg (fun z => z.obj 0) hs
  have h₁ : a.obj 1 = augmentationEdge.obj 1 := congrArg (fun z => z.obj 0) ht
  refine ComposableArrows.ext₁ h₀ h₁ ?_
  exact (subsingleton_augIdx_hom (a.obj 0) (a.obj 1)
    (by rw [h₀]; exact augmentationEdge_obj_degree.{u + 2} 0)
    (by rw [h₁]; exact augmentationEdge_obj_degree.{u + 2} 1)).elim _ _

open CartesianSections

/- On the restriction of the cone classifier, evaluation at [0] represents
the inverse image of the prescribed augmentation. -/
set_option backward.isDefEq.respectTransparency false in
private theorem restrictedZeroEvaluation
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hlim : IsLimitDiagram (oppositeCoconeDiagram (inverseImageCone V))) :
    let c : simplicialLeftCone Base.{u + 2}.op ⟶ catInfinity.{u + 1} :=
      oppositeCoconeDiagram (inverseImageCone V) ≫ (opFunctorCompOpFunctorIso.app _).hom
    let k := opObjEquiv.symm zeroVertex.{u}
    let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation ≫ V)
    let b := rTopOpToLTop.app (op ⦋1⦌) (opObjEquiv.symm a)
    AreEquivalentFunctors
      (cartesianSectionsEvaluation
        (Limits.pullback.snd (cartesianClassifierPullback (oppositeLimitConeDiagram c)).hom.hom
          (simplicialRightConeDiagram.app Base.op.op)) (opObjEquiv.symm k))
      ((SSet.uliftFunctor.{u + 2, u + 1}).map (edgeInverseImage (Edge.mk' b))) := by
  intro c k a b
  apply areEquivalentFunctors_restrictedCartesianSectionsEvaluation_simplicialLeftConeLeg
    c ((isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff _).2 hlim) k
      (C := catInfinity.vertexEquiv ((LTop : SSet).δ 1 b).1)
      (D := catInfinity.vertexEquiv ((LTop : SSet).δ 0 b).1) (edgeInverseImage (Edge.mk' b))
  change _ = ((catInfinity.edgeEquiv _ _).symm
    (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex b.1))).val
  rw [Equiv.symm_apply_apply]
  apply SSet.yonedaEquiv.injective
  change _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.1)
  rw [Equiv.apply_symm_apply]
  unfold c inverseImageCone
  rw [augmentedSimplicialObjectConeEquiv_apply, Category.assoc,
    oppositeCoconeDiagram_postcomp, Category.assoc, ← Category.assoc,
    SSet.yonedaEquiv_comp, zeroIndexLeg]
  unfold b a
  rw [SSet.yonedaEquiv_comp]
  rfl

end HigherToposTheory.ShiftSection
