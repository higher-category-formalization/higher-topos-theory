module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
public import HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeRepresentedClassifierTransport
import all HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter5.SubcategoryLimitTransfer
import HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalIdentityGraph

/-!
# Evaluation at the canonical marked initial target

The chosen opposite coefficient arrow lands in the initial-target
restriction on the whole represented source. The marked evaluation
is exactly the composite with its inclusion.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EtaleSliceFibration
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ToposShape

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_actualStrictSliceChart
    {Z : MarkedSSetOver sliceClassifierSpaces.{u}}
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let I := (Δ[1] : SSet.{u + 1})
    let E := (ihom I).obj C
    let p := targetEval C
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let b : (Δ[0] : SSet.{u + 2}) ⟶ sliceClassifierSpaces.{u} := SSet.const (ULift.up K)
    let q := Z.hom.hom
    ∀ (c : U.obj E ⟶ Z.left.obj), c ≫ q = U.map p →
      (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ U.obj E, HigherToposTheory.IsCartesianEdge (U.map p) e →
        HigherToposTheory.IsCartesianEdge q (e ≫ c)) →
      categoricalEquivalences c →
      ∀ (J : U.obj (fixedTargetArrowFiber d) ⟶ pullback q b),
        J ≫ pullback.fst q b = U.map (pullback.fst p d) ≫ c →
        categoricalEquivalences J := by
  intro C I E p U d b q c hc hcCart hcEq J hJ
  let b' := (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ U.map d
  have hb : b' = b := by
    apply SSet.yonedaEquiv.injective
    rfl
  let e := uliftFiberIso p d ≪≫ pullback.congrHom (rfl : U.map p = U.map p) hb
  have he : e.hom ≫ pullback.fst (U.map p) b = U.map (pullback.fst p d) := by
    change (uliftFiberIso p d).hom ≫ (pullback.congrHom rfl hb).hom ≫ pullback.fst (U.map p) b = _
    rw [pullback.congrHom_hom, pullback.lift_fst]
    exact uliftFiberIso_hom_fst p d
  let f := baseChangeMap hc b
  have hF : f ≫ pullback.fst q b = pullback.fst (U.map p) b ≫ c := pullback.lift_fst _ _ _
  have hE : J = e.hom ≫ f := by
    apply pullback.hom_ext
    · rw [hJ, Category.assoc, hF, ← Category.assoc, he]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hP := isCartesianFibration_uliftFunctor_map (isCartesianFibration_targetEval isInfinityTopos_spaces)
  have hQ := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1
  have hf : categoricalEquivalences f := by
    have hAll := (cartesianFibrationEquivalence_tfae hP hQ c hc hcCart).out 1 2
    exact ((hAll.1 (.of_categoricalEquivalences _ hcEq)) b).categoricalEquivalences
  rw [hE]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) hf

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isFinal_source_of_charted_actualSliceCanonicalUnit
    {B : SSet.{u + 2}} {Z : MarkedSSetOver B} (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (K : spaces.{u} _⦋0⦌) (b : (Δ[0] : SSet.{u + 2}) ⟶ B) :
    let C := spaces.{u}
    let _I := (Δ[1] : SSet.{u + 1})
    let A := (Δ[0] : SSet.{u + 1})
    let d : A ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let q := overcategoryToFixedTargetArrowFiber d
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    ∀ (J : U.obj P ⟶ pullback Z.hom.hom b), categoricalEquivalences J →
      let α := r ≫ U.map (SSet.yonedaEquiv.symm ((actualSliceCanonicalUnitEdge K).map q).edge) ≫ J
      IsFinal (pullback Z.hom.hom b) (α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  intro C I A d P q U r J hJ α
  let x := overcategoryVertex (Edge.id K)
  let y := q.app (op ⦋0⦌) x
  let : P.Quasicategory := (isInfinityTopos_targetEvalFiber isInfinityTopos_spaces K).quasicategory
  let : (U.obj P).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : InnerFibration Z.hom.hom :=
    ((MarkedSSet.rlp_markedAnodyne_toSharp_iff _ _).1 hZ).1.innerFibration
  let : (pullback Z.hom.hom b).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ _)
  have hY : IsFinal P y := by
    have h := isFinal_overcategoryVertex_id K
    exact (SimplicialMap.isHFinal_iff_isFinal y).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        (.of_categoricalEquivalences _ (categoricalEquivalences_overcategoryToFixedTargetArrowFiber d)) x).2
        ((SimplicialMap.isHFinal_iff_isFinal x).2 h))
  have hYU : IsFinal (U.obj P) (ULift.up y) := isFinal_ulift_iff.2 hY
  have hJY : IsFinal (pullback Z.hom.hom b) (J.app (op ⦋0⦌) (ULift.up y)) :=
    (SimplicialMap.isHFinal_iff_isFinal _).1
      ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
        (.of_categoricalEquivalences _ hJ) (ULift.up y)).2
        ((SimplicialMap.isHFinal_iff_isFinal _).2 hYU))
  let e := (actualSliceCanonicalUnitEdge K).map q
  have hN : (SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
    have hFace := e.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at hFace
    simpa only [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using congrArg SSet.yonedaEquiv hFace
  have hα : α.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      J.app (op ⦋0⦌) (ULift.up y) := by
    change J.app (op ⦋0⦌) ((U.map (SSet.yonedaEquiv.symm e.edge)).app (op ⦋0⦌)
      (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
    change J.app (op ⦋0⦌)
      (ULift.up ((SSet.yonedaEquiv.symm e.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
    rw [hN]
  rw [hα]
  exact hJY

private theorem isInitial_of_markedArrow_homotopy_at_target
    {A V W : SSet.{v}} [A.Quasicategory] [V.Quasicategory] [W.Quasicategory]
    (a : (Δ[1] : SSet.{v}) ⟶ A) (c : (Δ[1] : SSet.{v}) ⟶ W)
    (G : A ⟶ V) (J : W ⟶ V) (hG : categoricalEquivalences G) (hJ : categoricalEquivalences J)
    (h : AreHomotopic (a ≫ G) (c ≫ J))
    (hc : IsInitial W (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsInitial A (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  let x := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  have : (Δ[1] : SSet.{v}).Quasicategory := inferInstance
  have hB := isInitial_of_categoricalEquivalences hJ hc
  have hA : IsInitial V (G.app (op ⦋0⦌) (a.app (op ⦋0⦌) x)) :=
    (isInitial_iff_of_areHomotopic_obj h x).2 hB
  exact (SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
      (.of_categoricalEquivalences G hG) _).1 ((SimplicialMap.isHInitial_iff_isInitial _).2 hA))

private theorem opEdgeMap_target_app {W : SSet.{v}} (f : (Δ[1] : SSet.{v}) ⟶ W) :
    (opEdgeMap f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  let a := (stdSimplex.opIso (⦋0⦌ : SimplexCategory)).inv
  have hδ : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫
      (stdSimplex.opIso ⦋1⦌).inv =
      a ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) := by
    apply SSet.yonedaEquiv.injective
    apply (SSet.opObjEquiv (X := (Δ[1] : SSet.{v}))).injective
    apply stdSimplex.objEquiv.injective
    ext t
    fin_cases t
    rfl
  have hPt : (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) ≫ opEdgeMap f =
      SSet.const (SSet.opObjEquiv.symm (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
    unfold opEdgeMap
    rw [← Category.assoc, hδ, Category.assoc, ← Functor.map_comp, stdSimplex.δ_one_eq_const,
      SSet.const_comp, opFunctor_map_const_vertex]
    exact Iso.inv_hom_id_assoc (stdSimplex.opIso ⦋0⦌) _
  rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at hPt
  simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hPt

set_option backward.isDefEq.respectTransparency false in
private theorem isInitial_target_of_exactMarkedCanonicalChart
    {D : SmallQuasicategory.{u + 1}} {W V : SSet.{u + 2}} [W.Quasicategory] [V.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[1] : SSet.{u + 1}) ⟶ catInfinity.lift D)
    (α : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[1] : SSet.{u + 1}) ⟶ W)
    (G : (SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.op ⟶ V) (J : W.op ⟶ V)
    (hG : categoricalEquivalences G) (hJ : categoricalEquivalences J)
    (h : AreHomotopic (SSet.opFunctor.map e ≫ (uliftOpIso D.1).inv ≫ G) (SSet.opFunctor.map α ≫ J))
    (hα : IsFinal W (α.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0)))) :
    let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
    let a := opEdgeMap (r ≫ e) ≫ (uliftOpIso D.1).inv
    IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.op)
      (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  intro r a
  let c := opEdgeMap (r ≫ α)
  let n := (stdSimplex.opIso (⦋1⦌ : SimplexCategory)).inv ≫ SSet.opFunctor.map r
  let : D.1.Quasicategory := D.2
  let : (catInfinity.lift D).Quasicategory := (quasicategory_ulift_iff _).2 D.2
  let : (catInfinity.lift D).op.Quasicategory := quasicategory_op
  let : D.1.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 2, u + 1}).obj D.1.op).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : W.op.Quasicategory := quasicategory_op
  have hC : IsInitial W.op (c.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [show c = opEdgeMap (r ≫ α) from rfl, opEdgeMap_target_app]
    exact (isFinal_iff_isInitial_op ((r ≫ α).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).1 hα
  have h' : AreHomotopic (a ≫ G) (c ≫ J) := by
    have h₁ : a = n ≫ SSet.opFunctor.map e ≫ (uliftOpIso D.1).inv := by
      simp only [a, n, opEdgeMap, Functor.map_comp, Category.assoc]
    have h₂ : c = n ≫ SSet.opFunctor.map α := by
      simp only [c, n, opEdgeMap, Functor.map_comp, Category.assoc]
    rw [h₁, h₂]
    simpa only [Category.assoc] using h.comp_left n
  exact isInitial_of_markedArrow_homotopy_at_target a c G J hG hJ h' hC

/-- The inclusion of the marked arrows ending in an initial object into all marked arrows. -/
def lTopInitialArrowCoefficientInclusion :
    Over.mk lTopArrowInitialProj.{u} ⟶
      Over.mk (MarkedSSet.coefficientProjection (Δ[1] : SSet.{u + 2}) lTopMarkedFibration.{u}) :=
  Over.homMk lTopArrowInitialSub.{u}.ι rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lTopCoeffInitialArrowEvaluation_comp_inclusion
    (X : SSet.{u + 1}) (hX : IsInfinityTopos.{u, u + 1} X)
    (a : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
    (ha : IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op)
      (a.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    lTopCoeffInitialArrowEvaluation X hX a ha ≫ lTopInitialArrowCoefficientInclusion =
      lTopInverseImageCoefficientInclusion X ≫ coefficientProjectionPre a lTopMarkedFibration.{u} := by
  apply Over.OverMorphism.ext
  exact lTopCoeffInitialArrowEvaluation_left_comp X hX a ha

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation by the same chosen opposite coefficient arrow factors through
the initial-target marked arrows over the entire represented source. -/
theorem exists_actualSliceWholeMarkedInitialArrow
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2})) (K : spaces.{u} _⦋0⦌)
    {W : SSet.{u + 2}} [W.Quasicategory]
    (e : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[1] : SSet.{u + 1}) ⟶
      catInfinity.lift (actualSliceRawClassifierCoefficient ψ K))
    (α : (SSet.uliftFunctor.{u + 2, u + 1}).obj (Δ[1] : SSet.{u + 1}) ⟶ W)
    (hα : IsFinal W (α.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0)))) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let P := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (d ≫ b)))
    let D := actualSliceRawClassifierCoefficient ψ K
    let X := D.1
    let Z := lTopMarkedFibration.{u}
    let p := MarkedSSet.coefficientProjection ((SSet.uliftFunctor.{u + 2, u + 1}).obj X.op) Z
    let Q := (Over.pullback b).obj (Over.mk (lTopInverseImageCoeffProj X))
    let j := lTopInverseImageCoefficientInclusion X
    let u := (actualSliceClassifierSliceMap ψ K).left.app (op ⦋0⦌) (overcategoryVertex (Edge.id k))
    ∀ s : P ⟶ Q,
      let v := ((s ≫ (Over.pullback b).map j).left ≫ pullback.fst p b).app (op ⦋0⦌) u
      let G := coefficientVertexFunctor rlp_lTopMarkedFibration.{u} v
      let V := pullback Z.hom.hom (SSet.const (X := (Δ[0] : SSet.{u + 2})) (p.app (op ⦋0⦌) v))
      let r := (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv
      let a := opEdgeMap (r ≫ e) ≫ (uliftOpIso X).inv
      categoricalEquivalences G →
      ∀ J : W.op ⟶ V, categoricalEquivalences J →
        AreHomotopic (SSet.opFunctor.map e ≫ (uliftOpIso X).inv ≫ G) (SSet.opFunctor.map α ≫ J) →
      ∃ m : P ⟶ (Over.pullback b).obj (Over.mk lTopArrowInitialProj.{u}),
        m ≫ (Over.pullback b).map lTopInitialArrowCoefficientInclusion =
          s ≫ (Over.pullback b).map j ≫ (Over.pullback b).map (coefficientProjectionPre a Z) := by
  intro B b k d P D X Z p Q j u s v G V r a hG J hJ h
  let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : V.Quasicategory := quasicategory_of_innerFibration (pullback.snd Z.hom.hom _)
  have ha := isInitial_target_of_exactMarkedCanonicalChart e α G J hG hJ h hα
  let F := lTopCoeffInitialArrowEvaluation X (isInfinityTopos_actualSliceRawClassifierCoefficient ψ K) a ha
  let U := Over.pullback b
  refine ⟨s ≫ U.map F, ?_⟩
  rw [Category.assoc, ← Functor.map_comp, lTopCoeffInitialArrowEvaluation_comp_inclusion, Functor.map_comp]

end
end HigherToposTheory.ToposShape
