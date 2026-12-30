module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.CechOfDiagram
public import HigherToposTheory.Chapter6.SimplicialCoskeleton

import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution

/-!
# Existence of the original diagram-valued Čech nerve

Limits in the functor quasicategory exist and are detected by evaluation.
The original augmented degree-zero truncation is the augmentation edge.
Its outgoing comma shapes are countable, so countable limits in the target suffice.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity

open PointwiseKanExtension SemiSimplexCoskeletal GroupoidResolution SimplicialCoskeleton

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- Existence of limits of all simplicial shapes in the diagram universe.

The shapes live in the same universe as `X`, so for an `X` whose mapping spaces are not
essentially subsingletons this is stronger than completeness in the sense of HTT (compare
Freyd's theorem). The results below only use `AdmitsCountableLimits`. -/
@[expose] def AdmitsSmallLimits (X : SSet.{u}) : Prop :=
  ∀ {K : SSet.{u}} (D : K ⟶ X), ∃ c : simplicialLeftCone K ⟶ X,
    simplicialJoinInr _ _ ≫ c = D ∧ IsLimitDiagram c

private abbrev CountablySmall (K : SSet.{u}) : Prop :=
  IsKappaSmall K (Cardinal.aleph.{u} 1)

private theorem countablySmall_of_op {K : SSet.{u}} (hK : CountablySmall K.op) :
    CountablySmall K := by
  let : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  apply isKappaSmall_of_degree Cardinal.aleph0_lt_aleph_one
  intro d
  exact (hasCardinalLT_degree_of_isKappaSmall hK d).of_injective SSet.opObjEquiv.symm
    SSet.opObjEquiv.symm.injective

/-- The outgoing comma shape of a full subcategory of a countable simplicial set is
countable. -/
theorem countablySmall_rightCommaLink {B : SSet.{u}} (hB : IsKappaSmall B (Cardinal.aleph.{u} 1))
    (P : ObjectProperty B.HomotopyCategory) (x : B _⦋0⦌) :
    IsKappaSmall (rightCommaLink P x) (Cardinal.aleph.{u} 1) :=
  countablySmall_of_op (IsKappaSmall.of_mono
    (AugmentedParallelPair.countablySmall_comma (SimplicialCoskeleton.countablySmall_op hB)
      (oppositeObjectProperty P) (SSet.opObjEquiv.symm x))
    (oppositeRightCommaLinkIso P x).hom)

private theorem oppositeColimitExists_of_countableLimits {X : SSet.{u}}
    (hX : AdmitsCountableLimits X) {K : SSet.{u}} (hK : CountablySmall K) (q : K.op ⟶ X.op) :
    ∃ c : simplicialRightCone K.op ⟶ X.op,
      simplicialRightConeDiagram.app K.op ≫ c = q ∧ IsColimitDiagram c := by
  let f : K ⟶ X := SSet.opEquivalence.functor.preimage q
  have hf : SSet.opFunctor.map f = q := SSet.opEquivalence.functor.map_preimage q
  obtain ⟨c, hc, hCol⟩ := hX hK f
  refine ⟨oppositeLimitConeDiagram c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).1 hCol⟩
  rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
    ← CategoryTheory.Functor.map_comp]
  exact (congrArg SSet.opFunctor.map hc).trans hf

private theorem functorLimitExists {X S K : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (hK : CountablySmall K) (D : K ⟶ (ihom S).obj X) :
    ∃ c : simplicialLeftCone K ⟶ (ihom S).obj X,
      simplicialJoinInr _ _ ≫ c = D ∧ IsLimitDiagram c := by
  let I := functorOppositeIso S X
  let : X.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj X).Quasicategory := functorSimplicialSet_quasicategory S X
  let : ((ihom S).obj X).op.Quasicategory := quasicategory_op
  let : ((ihom S.op).obj X.op).Quasicategory := functorSimplicialSet_quasicategory S.op X.op
  let q := SSet.opFunctor.map D ≫ I.hom
  obtain ⟨d, hd, hCol⟩ := exists_colimitDiagram_functorSimplicialSet q
    (fun s ↦ oppositeColimitExists_of_countableLimits hX hK (q ≫ evalAtVertex s X.op))
  let z := (simplicialLeftConeOpIso K).hom ≫ d ≫ I.inv
  let c : simplicialLeftCone K ⟶ (ihom S).obj X := SSet.opEquivalence.functor.preimage z
  have hc : SSet.opFunctor.map c = z := SSet.opEquivalence.functor.map_preimage z
  have ho : oppositeLimitConeDiagram c = d ≫ I.inv := by
    rw [oppositeLimitConeDiagram, hc, Iso.inv_hom_id_assoc]
  refine ⟨c, ?_, (isLimitDiagram_iff_isColimitDiagram_opposite c).2 ?_⟩
  · apply SSet.opEquivalence.functor.map_injective
    change SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) = SSet.opFunctor.map D
    rw [CategoryTheory.Functor.map_comp, hc, ← simplicialLeftConeOpIso_inv_diagram K]
    dsimp only [z]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc, hd]
    dsimp only [q]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [ho]
    exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.inv) d).2 hCol

private theorem isLimitDiagram_evalAtVertex {X S K : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X) (hK : CountablySmall K)
    (c : simplicialLeftCone K ⟶ (ihom S).obj X)
    (hc : IsLimitDiagram c) (s : S _⦋0⦌) : IsLimitDiagram (c ≫ evalAtVertex s X) := by
  let I := functorOppositeIso S X
  let : X.op.Quasicategory := quasicategory_op
  let : ((ihom S).obj X).Quasicategory := functorSimplicialSet_quasicategory S X
  let : ((ihom S).obj X).op.Quasicategory := quasicategory_op
  let q := oppositeLimitConeDiagram c ≫ I.hom
  have hq : IsColimitDiagram q :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso I.hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite _).1 hc)
  have hs := (isColimitDiagram_functorSimplicialSet_iff q
    (fun s ↦ oppositeColimitExists_of_countableLimits hX hK
      ((simplicialRightConeDiagram.app K.op ≫ q) ≫ evalAtVertex s X.op))).1 hq (opObjEquiv.symm s)
  apply (isLimitDiagram_iff_isColimitDiagram_opposite _).2
  rw [show oppositeLimitConeDiagram (c ≫ evalAtVertex s X) =
      oppositeLimitConeDiagram c ≫ SSet.opFunctor.map (evalAtVertex s X) from by
    simp only [oppositeLimitConeDiagram, CategoryTheory.Functor.map_comp, Category.assoc]]
  change IsColimitDiagram ((oppositeLimitConeDiagram c ≫ I.hom) ≫
    evalAtVertex (opObjEquiv.symm s) X.op) at hs
  rw [Category.assoc, show I.hom ≫ evalAtVertex (opObjEquiv.symm s) X.op =
    SSet.opFunctor.map (evalAtVertex s X) from functorOppositeIso_evaluation s] at hs
  exact hs

private theorem exists_cechNerveOf_of_zeroTruncationLimits {Y : SSet.{u}} [Y.Quasicategory]
    (hY : HasZeroTruncationLimits Y) {a b : Y _⦋0⦌} (f : Y.Edge a b) :
    ∃ Q : AugmentedSimplicialObjectIn Y, IsCechNerveOf Q f := by
  let j := truncatedAugmentationEdgeMap.{u}
  have hj : j ≫ truncatedAugmentedSimplexInclusion 0 = augmentationEdgeMap :=
    Subcomplex.lift_ι _ _
  have : Mono (j ≫ truncatedAugmentedSimplexInclusion 0) := hj.symm ▸ mono_augmentationEdgeMap
  have : Mono j := mono_of_mono _ (truncatedAugmentedSimplexInclusion 0)
  let : Epi j := epi_truncatedAugmentationEdgeMap
  let : IsIso j := isIso_of_mono_of_epi j
  obtain ⟨Q, hQ, hCech⟩ := exists_cechNerve_of_zeroTruncationLimits hY
    (inv j ≫ SSet.yonedaEquiv.symm f.edge)
  refine ⟨Q, hCech, ?_⟩
  have he : j ≫ (truncatedAugmentedSimplexInclusion 0 ≫ Q) = SSet.yonedaEquiv.symm f.edge := by
    rw [hQ, IsIso.hom_inv_id_assoc]
  rw [← Category.assoc, hj, augmentationEdgeMap_comp] at he
  exact SSet.yonedaEquiv.symm.injective he

/-- The actual edge in the functor category has a Čech nerve. Every
evaluated column of its uncurried family is the Čech nerve of the
corresponding evaluated edge. -/
theorem exists_cechNerveOf_diagram {X : SSet.{u}} [X.Quasicategory]
    (hX : AdmitsCountableLimits X)
    {a b : ((ihom SimplexIndex.{u}).obj X) _⦋0⦌}
    (f : ((ihom SimplexIndex.{u}).obj X).Edge a b) :
    ∃ Q : AugmentedSimplicialObjectIn ((ihom SimplexIndex.{u}).obj X),
      IsCechNerveOf Q f ∧
      ∀ m : SimplexCategory, IsCechNerveOf (cechColumn (cechOfDiagram Q) m)
        (f.map (evalAtVertex (nerveVertex (op (AsSmall.up.obj m))) X)) := by
  let : ((ihom SimplexIndex.{u}).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hZero (x : (augmentedSimplicialObjectIndex.{u}) _⦋0⦌) :=
    countablySmall_rightCommaLink AugmentedParallelPair.countablySmall_augmentedIndex
      (truncatedAugmentedSimplexProperty 0) x
  obtain ⟨Q, hQ⟩ := exists_cechNerveOf_of_zeroTruncationLimits
    (fun x d ↦ functorLimitExists hX (hZero x) d) f
  refine ⟨Q, hQ, fun m ↦ ?_⟩
  rw [cechColumn_cechOfDiagram]
  refine ⟨fun x ↦ ?_, ?_⟩
  · unfold inducedRightCommaCone
    rw [← Category.assoc]
    exact isLimitDiagram_evalAtVertex hX (hZero _) _ (hQ.1 x) _
  · change (evalAtVertex (nerveVertex (op (AsSmall.up.obj m))) X).app (op ⦋1⦌)
      (Q.app (op ⦋1⦌) augmentationEdge) = _
    rw [hQ.2]
    rfl

end

end HigherToposTheory.CoskeletalHypercoverEffectivity
