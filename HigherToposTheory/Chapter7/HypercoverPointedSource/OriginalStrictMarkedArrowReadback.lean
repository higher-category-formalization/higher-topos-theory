module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedJoinTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalMarkedNativeSimplex
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import HigherToposTheory.Chapter2.NerveSimplices

/-! The marked nerve sends an original strict triangle to its own
ordinary two-simplex after reading the exact native slice chart. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero
open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 215000

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment
attribute [local instance] CategoryTheory.uliftCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (a : Index (ObjectClass.split J X)) {j k : MarkedSource a} (f : j ⟶ k)

private theorem prefixTriangle_inv :
    (prefixPointJoinStdIso.{u + 1} 1).inv = (simplicialJoinStdIso.{u + 1} 0 1).inv := by
  let I := (prefixPointJoinStdIso.{u + 1} 1).symm ≪≫ simplicialJoinStdIso.{u + 1} 0 1
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 1).hom).1
  exact (BifibrantSliceNerve.stdSimplex_iso_unique I.hom).trans (Iso.inv_hom_id _).symm

private abbrev oppMark (j : MarkedSource a) :
    (op (complete a) : (KanIndex (ObjectClass.split J X))ᵒᵖ) ⟶ op (complete j.obj.left) :=
  Quiver.Hom.op j.obj.hom

private abbrev oppRefine : (op (complete k.obj.left) : (KanIndex (ObjectClass.split J X))ᵒᵖ) ⟶ op (complete j.obj.left) :=
  Quiver.Hom.op f.hom.left

private theorem strictMarkJoin_on_arrow :
    (prefixPointJoinStdIso.{u + 1} 1).inv ≫
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ NerveSimplices.edge f.op) ≫
        strictMarkJoin a =
    NerveSimplices.triangle (oppMark a k) (oppRefine a f) ≫
      ordinaryIndexMap (J := J) (X := X) := by
  let l : (Δ[0] : SSet.{u+1}) ⟶ nerve Pt.{u} := SSet.const (nerveVertex pt.{u})
  let r : (Δ[1] : SSet.{u+1}) ⟶ nerve (MarkedSource a)ᵒᵖ := NerveSimplices.edge f.op
  let Jn := LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u+1}
  let S := simplicialJoinStdIso.{u+1} 0 1
  let E := (nerveJoinIso Pt.{u} (MarkedSource a)ᵒᵖ).inv
  let T := strictMarkConeFunctor a
  let N := ordinaryIndexMap (J := J) (X := X)
  rw [prefixTriangle_inv]
  change S.inv ≫ Jn.map (𝟙 _ ×ₘ r) ≫ Jn.map (l ×ₘ 𝟙 _) ≫ E ≫ nerveMap T ≫ N = _
  have hJ : Jn.map (𝟙 _ ×ₘ r) ≫ Jn.map (l ×ₘ 𝟙 _) = Jn.map (l ×ₘ r) := by
    rw [← Jn.map_comp, prod_comp, Category.id_comp, Category.comp_id]
  have hT := nerveJoin_mixedTriangle pt.{u} f.op
  change S.inv ≫ Jn.map (l ×ₘ r) ≫ E = _ at hT
  rw [← Category.assoc (Jn.map _), hJ]
  calc
    _ = (S.inv ≫ Jn.map (l ×ₘ r) ≫ E) ≫ nerveMap T ≫ N := by
      simp only [Category.assoc]
    _ = (NerveSimplices.triangle (Join.edge pt (op k)) ((Join.inclRight Pt (MarkedSource a)ᵒᵖ).map f.op) ≫
        nerveMap T) ≫ N := by
      rw [← Category.assoc, hT]
    _ = _ := (congrArg (· ≫ N) (NerveSimplices.triangle_map T _ _)).trans rfl

private theorem markedArrow_op_native :
    SSet.opObjEquiv
      (SSet.yonedaEquiv (NerveSimplices.triangle (oppMark a k)
        (oppRefine a f) ≫ ordinaryIndexMap (J := J) (X := X))) =
    ordinaryChainSimplex (C := KanIndex (ObjectClass.split J X)) (ComposableArrows.mk₂ f.hom.left k.obj.hom) := by
  let e := simplicialNerveOppositeIso (KanIndex (ObjectClass.split J X))
  let c : ComposableArrows (KanIndex (ObjectClass.split J X)) 2 := ComposableArrows.mk₂ f.hom.left k.obj.hom
  let p := ordinaryChainSimplex c
  apply SSet.opObjEquiv.symm.injective
  rw [Equiv.symm_apply_apply, SSet.yonedaEquiv_comp]
  have hy : SSet.yonedaEquiv (X := nerve ((KanIndex (ObjectClass.split J X))ᵒᵖ))
      (NerveSimplices.triangle (oppMark a k) (oppRefine a f)) =
        ComposableArrows.mk₂ (oppMark a k) (oppRefine a f) :=
    Equiv.apply_symm_apply _ _
  rw [hy]
  apply (mono_iff_injective (e.hom.app (op ⦋2⦌))).1 inferInstance
  change e.hom.app (op ⦋2⦌) (e.inv.app (op ⦋2⦌)
    ((ordinaryToSimplicialNerve ((KanIndex (ObjectClass.split J X))ᵒᵖ)).app (op ⦋2⦌)
      (ComposableArrows.mk₂ (oppMark a k) (oppRefine a f)))) =
    e.hom.app (op ⦋2⦌) (SSet.opObjEquiv.symm p)
  rw [← ConcreteCategory.comp_apply, e.inv_hom_id_app, ConcreteCategory.id_apply]
  have hc : reverseNerveChain (KanIndex (ObjectClass.split J X)) c = ComposableArrows.mk₂ (oppMark a k) (oppRefine a f) :=
    ComposableArrows.ext₂ rfl rfl rfl rfl rfl
  exact (congrArg ordinaryChainSimplex hc.symm).trans
    (RelativeNerve.ordinaryChainSimplex_reverse (B := KanIndex (ObjectClass.split J X)) c).symm

private abbrev edgePoint (f : j ⟶ k) : (MarkedSourceNerve a) _⦋1⦌ :=
  ULift.up (nerve.edgeMk f.op).edge

private theorem strictMarkJoin_simplex (x : (MarkedSourceNerve a) _⦋1⦌) :
    (markedSliceSimplexChart (originalLiftedStage a) 1 ((strictMarkedSourceSlice a).app (op ⦋1⦌) x)).val =
      (prefixPointJoinStdIso.{u+2} 1).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u+2}) ×ₘ SSet.yonedaEquiv.symm x) ≫ liftedStrictMarkJoin a := by
  let Y := MarkedSourceNerve a
  let B := largeComparisonIndex J X
  let z : (Δ[0] : SSet.{u+2}) ⟶ B := SSet.const (originalLiftedStage a)
  let U := coherentMarkedSlice a
  let f : Y ⟶ U := strictMarkedSourceSlice a
  let y : (Δ[1] : SSet.{u+2}) ⟶ Y := SSet.yonedaEquiv.symm x
  let e := prefixPointJoinStdIso.{u+2} 1
  let E := simplicialUndercategoryHomEquiv z (Δ[1] : SSet.{u+2})
  let E' := simplicialUndercategoryHomEquiv z Y
  let T := liftedStrictMarkJoin a
  have hf : (E' f).val = T :=
    congrArg Subtype.val (E'.apply_symm_apply ⟨T, liftedStrictMarkJoin_left a⟩)
  calc
    _ = e.inv ≫ (E (SSet.yonedaEquiv.symm (f.app (op ⦋1⦌) x))).val :=
      markedSliceSimplexChart_val (originalLiftedStage a) 1 _
    _ = e.inv ≫ (E (y ≫ f)).val :=
      congrArg (fun t : (Δ[1] : SSet.{u+2}) ⟶ U => e.inv ≫ (E t).val)
        (SSet.yonedaEquiv_symm_comp x f).symm
    _ = e.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+2}) ×ₘ y) ≫ (E' f).val :=
      congrArg (e.inv ≫ ·) (simplicialUndercategoryHomEquiv_naturality z y f)
    _ = _ := congrArg (e.inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u+2}) ×ₘ y) ≫ ·) hf

private theorem strictMarkJoin_simplex_down :
    SSet.yonedaEquiv
      ((prefixPointJoinStdIso.{u+2} 1).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u+2}) ×ₘ SSet.yonedaEquiv.symm (edgePoint a f)) ≫ liftedStrictMarkJoin a) =
      ULift.up (SSet.yonedaEquiv (NerveSimplices.triangle (oppMark a k) (oppRefine a f) ≫
        ordinaryIndexMap (J := J) (X := X))) := by
  calc
    _ = ULift.up (SSet.yonedaEquiv
      ((prefixPointJoinStdIso.{u+1} 1).inv ≫ LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
        (𝟙 (Δ[0] : SSet.{u+1}) ×ₘ NerveSimplices.edge f.op) ≫ strictMarkJoin a)) := by
      have h := lift_markTriangle_pointJoin (NerveSimplices.edge f.op) (strictMarkJoin a)
      have hx : SSet.yonedaEquiv (NerveSimplices.edge f.op) = (nerve.edgeMk f.op).edge := by
        exact (SSet.yonedaEquiv (X := nerve (MarkedSource a)ᵒᵖ) (n := ⦋1⦌)).apply_symm_apply
          (ComposableArrows.mk₁ f.op)
      rw [hx] at h
      rw [liftedStrictMarkJoin]
      exact h
    _ = _ := congrArg (fun t : (Δ[2] : SSet.{u+1}) ⟶ comparisonIndex J X =>
      ULift.up (SSet.yonedaEquiv t)) (strictMarkJoin_on_arrow a f)

/-- The actual strict marked arrow reads as its original ordinary
triangle in the unlifted native slice chart. -/
theorem nativeMarkedSimplex_strictArrow :
    nativeMarkedSimplex a 1 ((strictMarkedSourceSlice a).app (op ⦋1⦌) (edgePoint a f)) =
      ordinaryChainSimplex (C := KanIndex (ObjectClass.split J X)) (ComposableArrows.mk₂ f.hom.left k.obj.hom) := by
  have hY := congrArg (SSet.yonedaEquiv (X := largeComparisonIndex J X))
    (strictMarkJoin_simplex a (edgePoint a f))
  have h := hY.trans (strictMarkJoin_simplex_down a f)
  exact (congrArg (fun s : (largeComparisonIndex J X) _⦋2⦌ => SSet.opObjEquiv s.down)
    h).trans (markedArrow_op_native a f)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
