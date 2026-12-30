module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import all HigherToposTheory.Chapter5.FactorizationSystems
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import HigherToposTheory.Chapter4.NerveHomotopyTheorems
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import LeanFormalizations.Quasicategories.KanFiberEquivalence

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (leftFibrations core_fiber_comparison_homotopyEquivalence HasSimplicialHomotopyInverse
    leftFibrations_le_innerFibrations fullyFaithfulSSetULift kanComplex_ulift_iff uliftStdIso)
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableAdjointFunctor

set_option backward.isDefEq.respectTransparency false in
/-- A small model of the original strict point fiber gives a small model
of the Kan complex at that vertex of the enlarged printed point label. -/
theorem point_label_value_essentiallySmall {B : SSet.{u + 1}} [B.Quasicategory]
    (y x : B _⦋0⦌)
    (hx : IsEssentiallySmallSpace.{u}
      (simplicialUndercategoryFiber (SSet.const y : Δ[0] ⟶ B) (SSet.const x))) :
    IsEssentiallySmallSpace.{u}
      (spaces.vertexEquiv ((printedCovariantYonedaRestriction y).app (op ⦋0⦌) (ULift.up x))).obj := by
  let L := ClassifierBaseLift.{u}
  let U := L.obj B
  let b := printedCovariantYonedaRestriction y
  let π := pointedSpacesProjection.{u+1}
  let a : (Δ[0] : SSet.{u + 1}) ⟶ B := SSet.const x
  let v : (Δ[0] : SSet.{u + 2}) ⟶ U := SSet.const (ULift.up x)
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  let p' := simplicialUndercategoryProjection (SSet.const (ULift.up y) : Δ[0] ⟶ U)
  let q := pullback.snd π b
  let X := spaces.vertexEquiv (b.app (op ⦋0⦌) (ULift.up x))
  let e := liftPointUnderIso.{u+1,u+2} y
  let d := uliftStdIso.{u + 1,u + 2} ⦋0⦌
  have hd : L.map a = d.hom ≫ v := by
    apply (cancel_epi d.inv).1
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rfl
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L ClassifierBaseLift SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  let sq : IsPullback (L.map (pullback.fst p a) ≫ e.hom.left)
      (L.map (pullback.snd p a) ≫ d.hom) p' v :=
    ((IsPullback.of_hasPullback p a).map L).of_iso (Iso.refl _)
    ((Over.forget U).mapIso e) d (Iso.refl _)
    (by simp) (by simp) (by simpa using e.hom.w.symm) (by simpa using hd)
  let j : L.obj (pullback p a) ≅ pullback p' v := sq.isoPullback
  obtain ⟨⟨m, hm⟩, _⟩ := covariantZigzag_exists_comparison
    (printedPointUnder_zigzag y (AreHomotopic.refl b))
  let m' := ((Over.pullback v).map m).left
  let : U.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff B).2 inferInstance
  have hp' : leftFibrations p' := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hq : leftFibrations q :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback π b) leftFibrations_pointedSpacesProjection
  have hm' : HasSimplicialHomotopyInverse m' :=
    core_fiber_comparison_homotopyEquivalence hp' hq m.left m.w v hm
  have hv : v ≫ b = SSet.const (spaces.ofKan X) := by
    rw [SSet.const_comp, spaces.ofKan_vertexEquiv]
  let k : pullback q v ≅ pointedSpaceFiber (spaces.ofKan X) :=
    pullbackLeftPullbackSndIso π b v ≪≫
      eqToIso (congrArg (pullback π ·) hv) ≪≫ pullbackSymmetry _ _
  obtain ⟨K, hK, hKan, f, hf⟩ := hx
  let g := liftedSpaceToPointedFiber X
  obtain ⟨r, hr₀, hr₁⟩ := liftedSpaceToPointedFiber_inverse X
  let ff := fullyFaithfulSSetULift.{u + 1,u + 2}
  let t : L.obj K ⟶ L.obj X.obj := L.map f ≫ j.hom ≫ m' ≫ k.hom ≫ r
  have ht : simplicialGeometricWeakEquivalences t := by
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff f).2 hf)
      (simplicialGeometricWeakEquivalences.comp_mem _ _
        (simplicialGeometricWeakEquivalences.of_isIso j.hom)
        (simplicialGeometricWeakEquivalences.comp_mem _ _
          (simplicialGeometricWeakEquivalences_of_homotopyInverse hm')
          (simplicialGeometricWeakEquivalences.comp_mem _ _
            (simplicialGeometricWeakEquivalences.of_isIso k.hom)
            (simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨g, hr₁, hr₀⟩))))
  refine ⟨K, hK, hKan, ff.preimage t, ?_⟩
  apply (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1
  rwa [ff.map_preimage]


set_option backward.isDefEq.respectTransparency false in
private noncomputable def oppositePointFiberIso {D : SSet.{u + 1}} (x y : D _⦋0⦌) :
    (simplicialUndercategoryFiber (SSet.const (SSet.opObjEquiv.symm y) : Δ[0] ⟶ D.op)
      (SSet.const (SSet.opObjEquiv.symm x))).op ≅ HigherToposTheory.rightMappingSpace x y := by
  let O := SSet.opFunctor.{u+1}
  let e := SSet.opFunctorCompOpFunctorIso.app D
  let d := SSet.stdSimplex.opIso.{u+1} ⦋0⦌
  let p := simplicialUndercategoryProjection (SSet.const (SSet.opObjEquiv.symm y) : Δ[0] ⟶ D.op)
  let a : (Δ[0] : SSet.{u+1}) ⟶ D.op := SSet.const (SSet.opObjEquiv.symm x)
  let s := simplicialOvercategoryProjection (SSet.const y : Δ[0] ⟶ D)
  let b : (Δ[0] : SSet.{u+1}) ⟶ D := SSet.const x
  have h : O.map a ≫ e.hom = d.hom ≫ b := by
    rw [LeanFormalizations.Quasicategories.opFunctor_map_const_vertex, Category.assoc]
    exact congrArg (d.hom ≫ ·) (oppositeVertexPoint x)
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let sq : IsPullback (O.map (pullback.fst p a) ≫ (pointSliceOppositeIso y).hom)
      (O.map (pullback.snd p a) ≫ d.hom) s b :=
    ((IsPullback.of_hasPullback p a).map O).of_iso (Iso.refl _)
    (pointSliceOppositeIso y) d e (by simp) (by simp)
    (pointSliceOppositeIso_projection y).symm h
  exact sq.isoPullback

private theorem essentiallySmallSpace_op {X : SSet.{u+1}}
    (hx : IsEssentiallySmallSpace.{u} X) : IsEssentiallySmallSpace.{u} X.op := by
  obtain ⟨K, hK, hKan, f, hf⟩ := hx
  let : K.KanComplex := hKan
  exact ⟨K.op, (fun d ↦ small_of_injective (SSet.opObjEquiv (n := d) (X := K)).injective),
    kanComplex_op_local, SSet.opFunctor.map f, (simplicialGeometricWeakEquivalences_opFunctor_map_iff f).2 hf⟩

/-- The smallness of the literal point overcategory fibers in the original
category is the smallness needed by the enlarged label on its opposite. -/
theorem pointOver_label_value_essentiallySmall {D : SSet.{u + 1}} [D.Quasicategory]
    (y x : D _⦋0⦌) (h : IsEssentiallySmallSpace.{u} (HigherToposTheory.rightMappingSpace x y)) :
    IsEssentiallySmallSpace.{u} (spaces.vertexEquiv ((printedCovariantYonedaRestriction
      (SSet.opObjEquiv.symm y : D.op _⦋0⦌)).app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm x)))).obj := by
  let O := SSet.opFunctor.{u+1}
  let e := oppositePointFiberIso x y
  let : D.op.Quasicategory := HigherToposTheory.quasicategory_op
  apply point_label_value_essentiallySmall
  exact essentiallySmallSpace_iso (O.mapIso e.symm ≪≫
      SSet.opFunctorCompOpFunctorIso.app _) (essentiallySmallSpace_op h)

end HigherToposTheory.PresentableAdjointFunctor
