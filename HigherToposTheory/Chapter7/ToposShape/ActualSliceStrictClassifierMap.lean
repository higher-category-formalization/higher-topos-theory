module

public import HigherToposTheory.Chapter7.ToposShape.ActualSliceClassifierTerminal
import all HigherToposTheory.Chapter4.RepresentableRightFibrations
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import all HigherToposTheory.Chapter6.RepresentableSubobjects
import all HigherToposTheory.Chapter6.GeneratedSieveImage
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEndReadback

/-!
# Literal classifier postcomposition on the strict source

Factor the actual postcomposition through the strict arrow fiber up to a
homotopy over the whole base, with exact value on the identity.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private theorem rightFibrations_actualStrictSource {C : SSet.{u}} [C.Quasicategory]
    (d : (Δ[0] : SSet.{u}) ⟶ C) :
    rightFibrations (pullback.fst (arrowEndpoint C 1) d ≫ arrowEndpoint C 0) := by
  let e := fatOvercategoryFixedTargetIso d
  have h : pullback.fst (arrowEndpoint C 1) d ≫ arrowEndpoint C 0 =
      e.inv ≫ fatOvercategoryProjection d := by
    rw [← fatOvercategoryFixedTargetIso_hom_source d, Iso.inv_hom_id_assoc]
  rw [h]
  exact rightFibrations.comp_mem _ _ (rightFibrations.of_isIso _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection d))

set_option backward.isDefEq.respectTransparency false in
/-- The lifted overcategory of spaces and the lifted literal strict arrow
fiber compare over the exact source projection. -/
def actualSliceStrictSourceComparison (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let i := pullback.fst (arrowEndpoint C 1) d
    let a := arrowEndpoint C 0
    let D : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const (ULift.up K)
    Over.mk (simplicialOvercategoryProjection D) ⟶ Over.mk (U.map (i ≫ a)) := by
  intro C B U d i a D
  let e := RepresentableSubobjects.pointSliceLiftIso.{u + 1, u + 2} K
  have h : e.inv ≫ U.map (simplicialOvercategoryProjection d) =
      simplicialOvercategoryProjection D := by
    rw [← RepresentableSubobjects.pointSliceLiftIso_projection K, Iso.inv_hom_id_assoc]
  exact Over.homMk (e.inv ≫ U.map (overcategoryToFixedTargetArrowFiber d)) (by
    change (e.inv ≫ U.map (overcategoryToFixedTargetArrowFiber d)) ≫ U.map (i ≫ a) =
      simplicialOvercategoryProjection D
    rw [Category.assoc, ← Functor.map_comp, overcategoryToFixedTargetArrowFiber_source, h])

set_option backward.isDefEq.respectTransparency false in
theorem rightFibrationPointwiseEquivalence_actualSliceStrictSourceComparison
    (K : spaces.{u} _⦋0⦌) :
    RightFibrationPointwiseEquivalence (actualSliceStrictSourceComparison K) := by
  let d : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u} := SSet.const K
  apply (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
    (actualSliceStrictSourceComparison K)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
    (rightFibrations_ulift (rightFibrations_actualStrictSource d))).2
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change categoricalEquivalences
    ((RepresentableSubobjects.pointSliceLiftIso.{u + 1, u + 2} K).inv ≫
      SSet.uliftFunctor.{u + 2, u + 1}.map (overcategoryToFixedTargetArrowFiber d))
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_uliftFunctor_map (categoricalEquivalences_overcategoryToFixedTargetArrowFiber d))


set_option maxHeartbeats 950000 in
set_option backward.isDefEq.respectTransparency false in
/-- The literal postcomposition map factors up to homotopy over the whole
space diagram through the strict arrow fiber. The factor sends its image
of the identity to the exact image of the original identity. -/
theorem exists_actualSliceClassifierSliceMap_throughStrictSource
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let i := pullback.fst (arrowEndpoint C 1) d
    let a := arrowEndpoint C 0
    let k : B _⦋0⦌ := ULift.up K
    let D : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let b := actualSliceOppositeBase ψ
    let Q := (Over.pullback b).obj (Over.mk (simplicialOvercategoryProjection (D ≫ b)))
    let S := Over.mk (U.map (i ≫ a))
    let v : (simplicialOvercategory D) _⦋0⦌ := overcategoryVertex (Edge.id k)
    let q := actualSliceStrictSourceComparison K
    let f := actualSliceClassifierSliceMap ψ K
    ∃ m : S ⟶ Q, SimplicialHomotopicOver (q ≫ m) f ∧
      m.left.app (op ⦋0⦌) (q.left.app (op ⦋0⦌) v) = f.left.app (op ⦋0⦌) v := by
  intro C B U d i a k D b Q S v q f
  let A := (Δ[0] : SSet.{u + 2})
  let P := Over.mk (simplicialOvercategoryProjection D)
  have hp : rightFibrations P.hom :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection D)
  have hs : rightFibrations S.hom := rightFibrations_ulift (rightFibrations_actualStrictSource d)
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hQ : rightFibrations Q.hom :=
    rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
      (isRightFibration_simplicialOvercategoryProjection (D ≫ b)))
  let z := q.left.app (op ⦋0⦌) v
  let : (simplicialOvercategory D).Quasicategory := quasicategory_simplicialOvercategory D
  let : InnerFibration S.hom := ⟨rightFibrations_le_innerFibrations _ hs⟩
  let : S.left.Quasicategory := quasicategory_of_innerFibration S.hom
  have hqe := (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence q hp hs).1
    (rightFibrationPointwiseEquivalence_actualSliceStrictSourceComparison K)
  have hv : IsFinal P.left v := isFinal_overcategoryVertex_id _
  have hz : IsFinal S.left z := (SimplicialMap.isHFinal_iff_isFinal z).1
    ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence hqe v).2
      ((SimplicialMap.isHFinal_iff_isFinal v).2 hv))
  let e : A ⟶ P.left := SSet.const v
  let eS : A ⟶ S.left := SSet.const z
  let eQ : A ⟶ Q.left := SSet.const (f.left.app (op ⦋0⦌) v)
  have heS : e ≫ q.left = eS := SSet.const_comp _ _
  have heQ : e ≫ f.left = eQ := SSet.const_comp _ _
  have hBase : eS ≫ S.hom = eQ ≫ Q.hom := by
    rw [← heS, ← heQ, Category.assoc, Category.assoc, Over.w q, Over.w f]
  let sq : CommSq eQ eS Q.hom S.hom := ⟨hBase.symm⟩
  have : HasLiftingProperty eS Q.hom := hz.rightAnodyneExtensions_point _ hQ
  let m : S ⟶ Q := Over.homMk sq.lift sq.fac_right
  have heM : eS ≫ m.left = eQ := sq.fac_left
  refine ⟨m, ?_, ?_⟩
  · apply WeakExponentialLimit.homotopicOver_of_rightAnodynePoint hQ e hv.rightAnodyneExtensions_point
    rw [Over.comp_left, ← Category.assoc, heS, heM, heQ]
  · have h := congrArg SSet.yonedaEquiv heM
    change SSet.yonedaEquiv ((SSet.const z : A ⟶ S.left) ≫ m.left) =
      SSet.yonedaEquiv (SSet.const (f.left.app (op ⦋0⦌) v)) at h
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h


private theorem sliceArrow_edge_injective {D : SSet.{u}} (y : D _⦋0⦌) :
    Function.Injective fun z : (simplicialOvercategory
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌ ↦ (GeneratedSieveImage.sliceArrow z).edge := by
  intro a b h
  apply (simplicialOvercategoryVertexEquiv (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D)).injective
  apply Subtype.ext
  dsimp only at h
  rw [GeneratedSieveImage.sliceArrow_edge, GeneratedSieveImage.sliceArrow_edge] at h
  have h' := SSet.yonedaEquiv.injective h
  rw [← SSet.yonedaEquiv_symm_zero a, ← SSet.yonedaEquiv_symm_zero b,
    ← simplicialOvercategoryVertexEquiv_apply_val, ← simplicialOvercategoryVertexEquiv_apply_val] at h'
  exact (cancel_epi (HigherToposTheory.simplicialJoinStdIso 0 0).inv).mp h'

set_option backward.isDefEq.respectTransparency false in
/-- The join-model identity maps to the literal strict identity arrow. -/
theorem overcategoryToFixedTargetArrowFiber_identity (K : spaces.{u} _⦋0⦌)
    (x : fixedTargetArrowFiber (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}) _⦋0⦌)
    (hx : (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ pullback.fst _ _ =
        SSet.const K ≫ curry (snd (Δ[1] : SSet.{u + 1}) spaces.{u})) :
    (overcategoryToFixedTargetArrowFiber (SSet.const K)).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id K)) = x := by
  let C := spaces.{u}
  let I := (Δ[1] : SSet.{u + 1})
  let A := (Δ[0] : SSet.{u + 1})
  let d : A ⟶ C := SSet.const K
  let i := pullback.fst (arrowEndpoint C 1) d
  let q := overcategoryToFixedTargetArrowFiber d
  let v := overcategoryVertex (Edge.id K)
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · have hArrow := arrowVertexEdge_overcategoryArrow v
    have h₀ := overVertexEdgeStruct_overcategoryVertex (Edge.id K)
    have h₁ : arrowVertexEquiv C (i.app (op ⦋0⦌) x) = SSet.const K := by
      have hCast : (SSet.const (i.app (op ⦋0⦌) x) : A ⟶ (ihom I).obj C) =
          curry (snd I A ≫ SSet.const K) := by
        rw [← SSet.const_comp, hx, ← curry_natural_left, whiskerLeft_snd]
      have hEq := congrArg SSet.yonedaEquiv hCast
      rw [SSet.yonedaEquiv_const] at hEq
      rw [hEq, arrowVertexEquiv_yonedaEquiv_curry, lift_snd_assoc, SSet.comp_const]
    have hId : SSet.yonedaEquiv.symm (Edge.id K).edge = (SSet.const K : I ⟶ C) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) K,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have h₂ : (overcategoryArrow d).app (op ⦋0⦌) v = i.app (op ⦋0⦌) x := by
      apply (arrowVertexEquiv C).injective
      apply SSet.yonedaEquiv.injective
      rw [← arrowVertexEdge_edge_eq, h₁, hArrow, h₀, ← hId, Equiv.apply_symm_apply]
    change SSet.yonedaEquiv.symm (q.app (op ⦋0⦌) v) ≫ i = SSet.yonedaEquiv.symm x ≫ i
    rw [← (SSet.yonedaEquiv_symm_comp v q), Category.assoc]
    exact (SSet.yonedaEquiv_symm_comp v (overcategoryArrow d)).trans
      (congrArg (fun z ↦ SSet.yonedaEquiv.symm z) h₂ |>.trans
        (SSet.yonedaEquiv_symm_comp x i).symm)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The comparison from the actual slice is based at the literal identity
arrow, whose underlying point is exactly the chosen contraction vertex. -/
theorem actualSliceStrictSourceComparison_identity
    (K : spaces.{u} _⦋0⦌) :
    let C := spaces.{u}
    let B := sliceClassifierSpaces.{u}
    let U := SSet.uliftFunctor.{u + 2, u + 1}
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const K
    let P := fixedTargetArrowFiber d
    let i : P ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj C := pullback.fst _ _
    let v := overcategoryVertex (Edge.id k)
    ∀ z : P _⦋0⦌,
      (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ P) ≫ i =
        SSet.const K ≫ curry (snd (Δ[1] : SSet.{u + 1}) C) →
      (actualSliceStrictSourceComparison K).left.app (op ⦋0⦌) v = (ULift.up z : (U.obj P) _⦋0⦌) := by
  intro C B U k d P i v z hz
  let v₀ := overcategoryVertex (Edge.id K)
  let e := RepresentableSubobjects.pointSliceLiftIso.{u + 1, u + 2} K
  let w : (U.obj (simplicialOvercategory d)) _⦋0⦌ := ULift.up v₀
  have he : e.hom.app (op ⦋0⦌) w = v := by
    apply sliceArrow_edge_injective k
    change (GeneratedSieveImage.sliceArrow (e.hom.app (op ⦋0⦌) w)).edge =
      (GeneratedSieveImage.sliceArrow (overcategoryVertex (Edge.id k))).edge
    exact (GeneratedSieveImage.sliceArrow_lift K v₀).trans (by
      rw [show v₀ = overcategoryVertex (Edge.id K) from rfl,
        GeneratedSieveImage.sliceArrow_overcategoryVertex_edge,
        GeneratedSieveImage.sliceArrow_overcategoryVertex_edge]
      rfl)
  have he' : e.inv.app (op ⦋0⦌) v = w := by
    rw [← he]
    change (e.hom ≫ e.inv).app (op ⦋0⦌) w = w
    rw [e.hom_inv_id]
    rfl
  have hz' := overcategoryToFixedTargetArrowFiber_identity K z hz
  change ((e.inv ≫ U.map (overcategoryToFixedTargetArrowFiber d)).app (op ⦋0⦌)) v = _
  change (U.map (overcategoryToFixedTargetArrowFiber d)).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) v) = _
  rw [he']
  exact congrArg ULift.up hz'

/-- A map of right fibrations on the original base is a pointwise equivalence
when it sends the given terminal representative to a terminal representative. -/
theorem rightFibrationPointwiseEquivalence_of_isFinal_image
    {X Y B : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] {p : X ⟶ B} {q : Y ⟶ B}
    (f : Over.mk p ⟶ Over.mk q)
    (hp : rightFibrations p) (hq : rightFibrations q)
    {x : X _⦋0⦌} (hx : IsFinal X x) (h : IsFinal Y (f.left.app (op ⦋0⦌) x)) :
    RightFibrationPointwiseEquivalence f := by
  apply (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence f hp hq).1
  apply contravariantHEquivalences_of_precomp
      (contravariantHEquivalences_rightFibrationPointInclusion_of_isFinal p x hx)
  apply contravariantHEquivalences_of_isRightAnodyne
  rw [Over.comp_left, show (rightFibrationPointInclusion p x).left = SSet.const x from rfl]
  have hpoint : IsRightAnodyne (SSet.const (X := (Δ[0] : SSet.{u})) (f.left.app (op ⦋0⦌) x)) :=
    (isRightAnodyne_iff_rightAnodyneExtensions _).2 h.rightAnodyneExtensions_point
  exact (SSet.const_comp x f.left).symm ▸ hpoint


set_option backward.isDefEq.respectTransparency false in
/-- To prove pointwise equivalence of the literal postcomposition map, it
suffices to show that the image of the actual identity is final in the
represented right fibration over the original space diagram. -/
theorem rightFibrationPointwiseEquivalence_actualSliceClassifierSliceMap_of_isFinal_identity_image
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let k : B _⦋0⦌ := ULift.up K
    let d : (Δ[0] : SSet.{u + 2}) ⟶ B := SSet.const k
    let _p := simplicialOvercategoryProjection d
    let q := simplicialOvercategoryProjection (d ≫ b)
    let v := overcategoryVertex (Edge.id k)
    let f := actualSliceClassifierSliceMap ψ K
    IsFinal (pullback q b) (f.left.app (op ⦋0⦌) v) → RightFibrationPointwiseEquivalence f := by
  intro B b k d p q v f h
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have hp := (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection d)
  have hq := rightFibrations.pullback_snd q b ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection (d ≫ b)))
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory d
  let : InnerFibration (pullback.snd q b) :=
    ⟨rightFibrations_le_innerFibrations _ hq⟩
  let : (pullback q b).Quasicategory := quasicategory_of_innerFibration (pullback.snd q b)
  let f' : Over.mk p ⟶ Over.mk (pullback.snd q b) := f
  exact rightFibrationPointwiseEquivalence_of_isFinal_image (p := p) (q := pullback.snd q b)
    f' hp hq (isFinal_overcategoryVertex_id k) h

end
end HigherToposTheory.ToposShape
