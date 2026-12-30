module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.FixedArrowCones
import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport

/-! # Edges from fixed-arrow cone apices -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

set_option maxHeartbeats 350000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fixedArrowEdge_slicePullbackToFixedArrow
    {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    (v : (sliceAt X Y) _⦋0⦌) :
    (fixedArrowEdge e ((slicePullbackToFixedArrow P).app (op ⦋0⦌) v)).edge =
      (P.overEdge v).edge := by
  have hInt : IntervalCorrespondence.intervalEdge ((slicePullbackToFixedArrow P).app (op ⦋0⦌) v) ≫
      fixedArrowToArrowsOver e = IntervalCorrespondence.intervalEdge v ≫ P.overMap := by
    rw [← slicePullbackToFixedArrow_toArrowsOver P, ← Category.assoc]
    apply congrArg (· ≫ fixedArrowToArrowsOver e)
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
  change SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge
    ((slicePullbackToFixedArrow P).app (op ⦋0⦌) v) ≫ fixedArrowToArrowsOver e) = _
  rw [hInt]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply, P.yonedaEquiv_symm_overEdge]

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem fixedArrowEdge_id_apex_map
    {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (J : ArrowsOver (Edge.id S) ⟶ ArrowsOver e)
    (hArrow : J ≫ ArrowsOver.toArrow e = ArrowsOver.toArrow (Edge.id S))
    (hInterval : J ≫ ArrowsOver.toInterval e = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    {m : ℕ} (Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S)) :
    ((fixedArrowEdge (Edge.id S) (limitConeApex (Q ≫ arrowOfSliceToFixedId S))).map J).edge =
      ((sphereCotensorApexEdge Q).map (ArrowsOver.ofSource e)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv
    (IntervalCorrespondence.intervalEdge (limitConeApex (Q ≫ arrowOfSliceToFixedId S)) ≫
      fixedArrowToArrowsOver (Edge.id S))) ≫ J = _
  rw [Equiv.symm_apply_apply]
  have hApexQ : limitConeApex (Q ≫ arrowOfSliceToFixedId S) =
      (arrowOfSliceToFixedId S).app (op ⦋0⦌) (limitConeApex Q) := by
    dsimp only [limitConeApex]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rw [hApexQ]
  apply pullback.hom_ext
  · rw [Category.assoc, hArrow]
    change _ = (SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge ≫ ArrowsOver.ofSource e) ≫
      ArrowsOver.toArrow e
    rw [Category.assoc (SSet.yonedaEquiv.symm _), ArrowsOver.ofSource_toArrow]
    have hInt : IntervalCorrespondence.intervalEdge ((arrowOfSliceToFixedId S).app (op ⦋0⦌) (limitConeApex Q)) ≫
        fixedArrowToArrowsOver (Edge.id S) =
        IntervalCorrespondence.intervalEdge (limitConeApex Q) ≫
          (arrowOfSliceToFixedId S ⊗ₘ 𝟙 Δ[1]) ≫ fixedArrowToArrowsOver (Edge.id S) := by
      rw [← Category.assoc]
      apply congrArg (· ≫ fixedArrowToArrowsOver (Edge.id S))
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
    rw [← Category.assoc, hInt, arrowOfSliceToFixedId_toArrowsOver, Category.assoc,
      pullback.lift_fst, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, ← Category.assoc]
    have hApexEdge : SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge =
        arrowVertexEquiv (sliceAt X S) (limitConeApex Q) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl
    rw [hApexEdge]
    change _ = ((Δ[1] : SSet.{u + 1}) ◁ (lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (limitConeApex Q)))) ≫ uncurry (overcategoryArrow (SSet.const S))
    exact congrArg (· ≫ uncurry (overcategoryArrow (SSet.const S)))
      (whiskerLeft_intervalEdge_eval (limitConeApex Q))
  · rw [Category.assoc, hInterval, SSet.comp_const]
    change _ = (SSet.yonedaEquiv.symm (sphereCotensorApexEdge Q).edge ≫ ArrowsOver.ofSource e) ≫
      ArrowsOver.toInterval e
    rw [Category.assoc (SSet.yonedaEquiv.symm _), ArrowsOver.ofSource_toInterval, SSet.comp_const]

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem slicePullbackToFixedArrow_vertex
    {X : SSet.{u + 1}} {S Y : X _⦋0⦌} {e : Edge S Y}
    (P : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm e.edge))
    (v : (sliceAt X Y) _⦋0⦌) :
    (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
      (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))).app (op ⦋0⦌)
      ((slicePullbackToFixedArrow P).app (op ⦋0⦌) v) =
    SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X)
      (curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        uncurry (IntervalCorrespondence.intervalEdge v ≫ P.square))) := by
  apply (arrowVertexEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)).injective
  rw [arrowVertexEquiv_functionSpaceVertexEquiv, arrowVertexEquiv_eq_lift_uncurry,
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    slicePullbackToFixedArrow, pullback.lift_fst, uncurry_natural_left, uncurry_curry,
    ← Category.assoc]
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_natural_left, uncurry_curry,
    ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ uncurry P.square)
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    · simp [IntervalCorrespondence.intervalEdge]

set_option maxHeartbeats 450000 in
set_option backward.isDefEq.respectTransparency false in
private theorem arrowOfSliceToFixedId_vertex
    {X : SSet.{u + 1}} {S : X _⦋0⦌} {a b : (sliceAt X S) _⦋0⦌} (l : Edge a b) :
    (pullback.fst (arrowEndpoint ((ihom (Δ[1] : SSet.{u + 1})).obj X) 1)
      (SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge (Edge.id S)))).app (op ⦋0⦌)
      ((arrowOfSliceToFixedId S).app (op ⦋0⦌) (LeanFormalizations.Quasicategories.arrowVertexOfEdge l)) =
    SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) ((ihom (Δ[1] : SSet.{u + 1})).obj X)
      (curry ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        uncurry (SSet.yonedaEquiv.symm l.edge ≫ overcategoryArrow (SSet.const S)))) := by
  apply (arrowVertexEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)).injective
  rw [arrowVertexEquiv_functionSpaceVertexEquiv, arrowVertexEquiv_eq_lift_uncurry,
    ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
    arrowOfSliceToFixedId, pullback.lift_fst, uncurry_natural_left, uncurry_curry,
    ← Category.assoc]
  apply uncurry_injective
  conv_lhs => rw [uncurry_natural_left, uncurry_curry, ← Category.assoc]
  conv_rhs => rw [uncurry_curry, uncurry_natural_left, ← Category.assoc]
  apply congrArg (· ≫ uncurry (overcategoryArrow (SSet.const S)))
  have heι : lift (𝟙 (Δ[1] : SSet.{u + 1}))
      (stdSimplex.isTerminalObj₀.from _ ≫
        SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge l)) ≫
      uncurry (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj (sliceAt X S))) =
      SSet.yonedaEquiv.symm l.edge := by
    rw [← arrowVertexEquiv_arrowVertexOfEdge l, arrowVertexEquiv_eq_lift_uncurry,
      show uncurry (SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge l)) =
        ((Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (LeanFormalizations.Quasicategories.arrowVertexOfEdge l)) ≫
          uncurry (𝟙 _) by rw [← uncurry_natural_left, Category.comp_id],
      ← Category.assoc]
    apply congrArg (· ≫ uncurry (𝟙 _))
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_snd_assoc, Category.assoc,
      whiskerLeft_fst, lift_fst, Category.comp_id, whiskerLeft_fst,
      braiding_hom_fst]
  · rw [Category.assoc, lift_snd, ← Category.assoc, Category.assoc (β_ _ _).hom, whiskerLeft_snd,
      ← heι, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ uncurry (𝟙 _))
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, Category.comp_id,
        whiskerLeft_fst, braiding_hom_snd]
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, Category.assoc,
        whiskerLeft_snd_assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc,
        braiding_hom_snd_assoc, ← Category.assoc (snd _ _),
        ← Category.assoc (fst _ _),
        stdSimplex.isTerminalObj₀.hom_ext (snd _ _ ≫ stdSimplex.isTerminalObj₀.from _)
          (fst _ _ ≫ stdSimplex.isTerminalObj₀.from _)]

end

end HigherToposTheory.RelativeBandFunctor
