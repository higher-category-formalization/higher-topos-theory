module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PrismApply
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation

/-!
HTT 6.3.5.13 (b″), pp. 625–626. The horizontal Cartesian transports of
the terminal shift square, following Keima Akasaka (Hub #4060, comment
8021263839). Both rows use the cylinders chosen in the correspondence mate.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v
namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
noncomputable section

section
variable {M Z S : SSet.{v}} {q : Z ⟶ S} {b : Δ[1] ⟶ S}
    {t : M ⟶ Z} {f : M ⟶ Δ[1]}
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}

/-- Project the chosen right cylinder into the total space. Its components
are the images of the very edges used to evaluate the mate. -/
private def RowCylinder (q : Z ⟶ S) (b : Δ[1] ⟶ S) (t : M ⟶ Z)
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r) : Prop :=
  let C := hr.choose.hom ≫ t
  C ≫ q = snd _ Δ[1] ≫ b ∧
    intervalFace _ 0 ≫ C = r ≫ inc f 0 ≫ t ∧
    intervalFace _ 1 ≫ C = inc f 1 ≫ t ∧
    ∀ y : (correspondenceFiber f 1) _⦋0⦌,
      IsCartesianEdge q (intervalEdge y ≫ C) ∧
      intervalEdge y ≫ C = SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t).edge

set_option backward.isDefEq.respectTransparency false in
private theorem rowCylinderOfPullback (hq : IsCartesianFibration q)
    (pb : IsPullback t f q b) (hr : (strictIntervalCorrespondence f).IsAssociatedRight r) :
    RowCylinder q b t hr := by
  have over : hr.choose.hom ≫ f = snd _ Δ[1] := hr.choose.over
  have src : intervalFace _ 0 ≫ hr.choose.hom = r ≫ inc f 0 :=
    hr.choose.atSource.trans (by simp [strictIntervalCorrespondence, sourceInclusion, inc, pt])
  have tgt : intervalFace _ 1 ≫ hr.choose.hom = inc f 1 :=
    hr.choose.atTarget.trans (by simp [strictIntervalCorrespondence, targetInclusion, inc, pt])
  unfold RowCylinder
  dsimp only
  refine ⟨?_, ?_, ?_, fun y ↦ ⟨?_, ?_⟩⟩
  · rw [Category.assoc, pb.w, ← Category.assoc, over]
  · rw [← Category.assoc, src, Category.assoc]
  · rw [← Category.assoc, tgt]
  · rw [← Category.assoc]
    exact (hq.isCartesianEdge_iff_of_isPullback pb _).1 (hr.choose_spec y)
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, rightCylinderEdge_yoneda, Category.assoc]

end

-- Over the walking arrow itself the chosen component traverses the whole interval.
example :
    let f := 𝟙 (Δ[1] : SSet.{v})
    let R := rightTransport f (isCartesianFibration_of_isIso f)
    ∃ y : (correspondenceFiber f 1) _⦋0⦌,
      SSet.yonedaEquiv.symm ((rightCylinderEdge f R.choose_spec.choose y).map f).edge = f := by
  intro f R
  have pb : IsPullback f f f f := IsPullback.of_id_fst
  have h := rowCylinderOfPullback (isCartesianFibration_of_isIso f) pb R.choose_spec
  let y := SSet.yonedaEquiv (pullback.lift (pt 1) (𝟙 Δ[0])
    (show pt 1 ≫ f = 𝟙 _ ≫ pt 1 by simp [f]))
  refine ⟨y, ?_⟩
  rw [← (h.2.2.2 y).2]
  exact R.choose_spec.choose.edge_over y

open DisjointCoproductPullback ProperGeometricMorphisms

/-- The four inclusions used by the corner functors lie over the actual
vertices of the classified square, including the transported top projection. -/
private theorem rowEndpointOver
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (hg : g = pullback.snd q (row e k)) (i : Fin 2) :
    intoTotal q e k g i ≫ q ≫ inverseImages X =
      SSet.const ((inverseImages X).app (op ⦋0⦌) (node e k i)) := by
  rw [← Category.assoc, (rowPoint q e k g hg i).w, Category.assoc,
    SSet.const_comp, SSet.comp_const]

/-- Both horizontal cylinders for the data of CylinderFaces. The side
identities hold for every realization of the same lifted component. -/
private theorem rowCylinders
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hv
    let R := rightTransport f hf
    let R' := rightTransport (P ≫ f) hf'
    let s := pullback.fst q (row e 0)
    let t := pullback.fst q (row e 1)
    let C' := R'.choose_spec.choose.hom ≫ s
    let C := R.choose_spec.choose.hom ≫ t
    RowCylinder q (row e 0) s R'.choose_spec ∧
    RowCylinder q (row e 1) t R.choose_spec ∧
    (∀ i, intoTotal q e 0 (P ≫ f) i ≫ q ≫ inverseImages X =
      SSet.const ((inverseImages X).app (op ⦋0⦌) (node e 0 i))) ∧
    (∀ i, intoTotal q e 1 f i ≫ q ≫ inverseImages X =
      SSet.const ((inverseImages X).app (op ⦋0⦌) (node e 1 i))) ∧
    ∀ J y L, LiftedComponent P f hf hf' R.choose_spec R'.choose_spec a q e s t J y L →
      leftSide ≫ L = intervalEdge ((a 1).1.app (op ⦋0⦌) y) ≫ C' ∧
      rightSide ≫ L = intervalEdge y ≫ C := by
  intro P f hf hf' a R R' s t C' C
  have ps : IsPullback s (P ≫ f) q (row e 0) := by
    unfold P f
    rw [transport_proj]
    exact IsPullback.of_hasPullback _ _
  have ht := rowCylinderOfPullback hq.1 ps R'.choose_spec
  have hb := rowCylinderOfPullback hq.1 (IsPullback.of_hasPullback q (row e 1)) R.choose_spec
  refine ⟨ht, hb, rowEndpointOver X q e 0 _ (transport_proj q e H h),
    rowEndpointOver X q e 1 f rfl, ?_⟩
  intro J y L hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hl, hr, _, _⟩ := hL
  exact ⟨hl.trans (ht.2.2.2 _).2.symm, hr.trans (hb.2.2.2 y).2.symm⟩

end
end HigherToposTheory.ShiftSection
