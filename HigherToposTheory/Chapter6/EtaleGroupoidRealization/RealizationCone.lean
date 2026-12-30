module

import all HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import all HigherToposTheory.Chapter6.CoequalizerSelfPullback
import HigherToposTheory.Chapter6.LTopPullbackTopoi
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter3.CartesianClassifierLimitSections
import HigherToposTheory.Chapter4.OppositeLimitDiagrams

/-!
HTT 6.3.5.13 (b″), pp. 625–626. The prescribed realization and its inverse
image cone. The terminal shift follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.AugmentedParallelPair
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

noncomputable section

private abbrev index := (simplexCategoryNerve.{u + 2}).op

private abbrev inverseImageMap : (rTop.{u} : SSet.{u + 2}) ⟶ catInfinity.{u + 1}.op :=
  rTopToLTopOp ≫ LTop.op.ι

private abbrev realizationCone (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :
    simplicialRightCone index ⟶ catInfinity.{u + 1}.op :=
  augmentedSimplicialObjectConeEquiv _ V ≫ inverseImageMap

-- The ordinary index embeds into the countable augmented index, as in #2658.
private theorem smallIndex : FunctorToTypes.Small.{u} index.{u} := by
  let : IsIso simplicialObjectAugmentationIso.{u + 2}.hom :=
    simplicialObjectAugmentationIso.isIso_hom
  have hCone : IsKappaSmall (simplicialRightCone index.{u}) (Cardinal.aleph.{u + 2} 1) :=
    @IsKappaSmall.of_mono _ _ _ countablySmall_augmentedIndex simplicialObjectAugmentationIso.hom
      (show Mono simplicialObjectAugmentationIso.{u + 2}.hom from inferInstance)
  have h : IsKappaSmall index.{u} (Cardinal.aleph.{u + 2} 1) :=
    @IsKappaSmall.of_mono _ _ _ hCone (simplicialJoinInl _ (Δ[0] : SSet.{u + 2}))
      (LeanFormalizations.Quasicategories.mono_inl _ _)
  intro n
  let : Small.{0} (index.{u}.obj n) := degreewiseSmall_of_countablySmall h n
  exact small_of_smallZero

variable {F : SimplicialObjectIn (rTop.{u} : SSet.{u + 2})}
  {V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})}

private theorem realizationCone_base (hV : IsGeometricRealization F V) :
    simplicialRightConeDiagram.app index ≫ realizationCone V = F ≫ inverseImageMap := by
  change simplicialJoinInl _ _ ≫ augmentedSimplicialObjectConeEquiv _ V ≫ _ = _
  rw [← Category.assoc, augmentedSimplicialObjectConeEquiv_inl, hV.1]

private theorem realizationCone_apex (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :
    simplicialRightConePoint.app index ≫ realizationCone V =
      V.augmentationVertex ≫ inverseImageMap := by
  change simplicialJoinInr _ _ ≫ augmentedSimplicialObjectConeEquiv _ V ≫ _ = _
  rw [← Category.assoc, augmentedSimplicialObjectConeEquiv_inr]

private theorem realizationCone_colimit (hV : IsGeometricRealization F V) :
    IsColimitDiagram (realizationCone V) := by
  let : FunctorToTypes.Small.{u} index.{u} := smallIndex
  let : FunctorToTypes.Small.{u} index.{u}.op := small_op_of_small
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  let q := augmentedSimplicialObjectConeEquiv _ V ≫ rTopToLTopOp
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      isCategoricalEquivalence_rTopToLTopOp.categoricalEquivalences _).2 hV.2
  have hl := (isColimitDiagram_iff_isLimitDiagram_opposite q).1 hq
  have hi := preservesSmallLimitsOfSize_LTop_ι.{u} (K := index.{u}.op) _
    ((isLimitDiagram_comp_iso_iff (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2}))
      _).2 hl)
  change IsColimitDiagram (q ≫ opFunctor.map LTop.ι)
  apply (isColimitDiagram_iff_isLimitDiagram_opposite _).2
  apply (isLimitDiagram_oppositeCoconeDiagram_catInfinity_iff _).1
  erw [oppositeCoconeDiagram_postcomp q (opFunctor.map LTop.ι), Category.assoc,
    (show opFunctor.map (opFunctor.map LTop.ι) ≫ (opFunctorCompOpFunctorIso.app largeCatInfinity).hom =
      (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).hom ≫ LTop.ι from
        opFunctorCompOpFunctorIso.hom.naturality LTop.ι)]
  exact hi

private theorem realizationCone_limit (hV : IsGeometricRealization F V) :
    IsLimitDiagram (oppositeCoconeDiagram (realizationCone V)) :=
  (isColimitDiagram_iff_isLimitDiagram_opposite _).1 (realizationCone_colimit hV)

/-- The classifier value is strictly the underlying category of the prescribed apex. -/
private theorem realizationCone_vertex (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) :
    opObjEquiv ((realizationCone V).app (op ⦋0⦌) (simplicialRightConeVertex index)) =
      (SSet.yonedaEquiv V.augmentationVertex).val := by
  unfold simplicialRightConeVertex
  rw [← SSet.yonedaEquiv_comp, realizationCone_apex, SSet.yonedaEquiv_comp]
  exact congrArg Subtype.val (rTopOpToLTop_vertex
    (opObjEquiv.symm (SSet.yonedaEquiv V.augmentationVertex)))

private theorem realizationCone_sections (hV : IsGeometricRealization F V)
    (Z : MarkedSSetOver index.{u}) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z (F ≫ inverseImageMap)) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv (SSet.yonedaEquiv V.augmentationVertex).val) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 index)) Z : SSet.{u + 2}),
      categoricalEquivalences f := by
  rw [← realizationCone_vertex V]
  exact exists_categoricalEquivalence_limit_cartesianSections _ Z hZ hp (realizationCone V)
    (realizationCone_base hV) (realizationCone_limit hV)

/-- Page 625, with exactly the realization supplied to the groupoid case of (b″). -/
private theorem etaleRealization_sections
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    ∃ f : catInfinity.lift (catInfinity.vertexEquiv (SSet.yonedaEquiv V.augmentationVertex).val) ⟶
      (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 index))
        (cartesianClassifierPullback (X ≫ rTopEt.{u}.ι ≫ inverseImageMap)) : SSet.{u + 2}),
      categoricalEquivalences f :=
  realizationCone_sections hV _ (cartesianClassifierPullback_rlp _) (Relation.EqvGen.refl _)

/-- Pages 625–626, with the prescribed shift augmentation at degree zero. -/
private theorem terminalShift_sections
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    let D : SimplicialObjectIn (rTop.{u} : SSet.{u + 2}) := X ≫ rTopEt.{u}.ι
    IsLimitDiagram (oppositeCoconeDiagram (realizationCone D.terminalShift)) ∧
      ∃ f : catInfinity.lift (catInfinity.vertexEquiv (SSet.yonedaEquiv (D.degree 0)).val) ⟶
        (MarkedSSet.flatMapOver (MarkedSSet.sharpDiagram (𝟙 index))
          (cartesianClassifierPullback (D.terminalShift.forget ≫ inverseImageMap)) : SSet.{u + 2}),
        categoricalEquivalences f := by
  intro D
  obtain ⟨hr, ha, -⟩ := terminalShift_rTopEt_realizes X
  refine ⟨realizationCone_limit hr, ?_⟩
  have h := realizationCone_sections hr _ (cartesianClassifierPullback_rlp _)
    (Relation.EqvGen.refl _)
  rw [ha] at h
  exact h

end

end HigherToposTheory.ShiftSection
