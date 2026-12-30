module

public import HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
public import HigherToposTheory.Chapter6.SmallUniversalColimits
import HigherToposTheory.Chapter2.CartesianVerticalCancellation
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import all HigherToposTheory.Chapter6.RelativeHomotopyOriginalSlices
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all HigherToposTheory.Chapter4.FixedTargetSliceComparison

/-!
# Cartesian lifts and the original pullback functor

The comparison with the strict arrow fiber reads a slice vertex as its
original arrow. A Cartesian lift then computes the value of any associated
pullback functor at that vertex.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private theorem degenerate_cospanFace (i : Fin 2) :
    stdSimplex.δ.{u} i.castSucc ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases i <;> fin_cases j <;> rfl

private theorem degenerate_firstFace :
    stdSimplex.δ.{u} (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
      stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j <;> rfl

private theorem hornFirst_face :
    horn₂₂.ι₀₂.{u} ≫ (horn 2 (2 : Fin 3)).ι = stdSimplex.δ (1 : Fin 3) :=
  horn.ι_ι _ _ _

private theorem hornLast_face :
    horn₂₂.ι₁₂.{u} ≫ (horn 2 (2 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) :=
  horn.ι_ι _ _ _

/-- The two Cartesian lifts of the original edge induce an isomorphism
inside its actual source fiber. Their endpoint maps are retained. -/
theorem exists_cartesianLiftSourceIso {E S : SSet.{u}} [S.Quasicategory]
    {p : E ⟶ S} (hp : IsCartesianFibration p) {u v : (Δ[1] : SSet.{u}) ⟶ E}
    (hU : IsCartesianEdge p u) (hV : IsCartesianEdge p v)
    (hTarget : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (0 : Fin 2) ≫ v)
    {e : (Δ[1] : SSet.{u}) ⟶ S} (hu : u ≫ p = e) (hv : v ≫ p = e)
    {a : (Δ[0] : SSet.{u}) ⟶ S} (ha : stdSimplex.δ (1 : Fin 2) ≫ e = a)
    (j k : (Δ[0] : SSet.{u}) ⟶ pullback p a)
    (hj : j ≫ pullback.fst p a = stdSimplex.δ (1 : Fin 2) ≫ u)
    (hk : k ≫ pullback.fst p a = stdSimplex.δ (1 : Fin 2) ≫ v) :
    Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv j) ≅ HomotopyCategory.mk (SSet.yonedaEquiv k)) := by
  let c : (Δ[2] : SSet.{u}) ⟶ S := stdSimplex.σ (0 : Fin 2) ≫ e
  let d : (Λ[2, 2] : SSet.{u}) ⟶ E := horn₂₂.isPushout.desc u v hTarget
  have hd₀ : horn₂₂.ι₀₂ ≫ d = u := horn₂₂.isPushout.inl_desc _ _ _
  have hd₁ : horn₂₂.ι₁₂ ≫ d = v := horn₂₂.isPushout.inr_desc _ _ _
  have hb (i : Fin 2) : stdSimplex.δ i.castSucc ≫ c = e := by
    rw [← Category.assoc, degenerate_cospanFace, Category.id_comp]
  let sq : CommSq d (horn 2 (2 : Fin 3)).ι p c := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, hd₀, hu, ← Category.assoc, hornFirst_face]
      exact (hb 1).symm
    · rw [← Category.assoc, hd₁, hv, ← Category.assoc, hornLast_face]
      exact (hb 0).symm⟩
  let : sq.HasLift := (HigherToposTheory.isCartesianEdge_iff_hasLift_lastOuterHorn p v).1 hV 0 sq
    ((congrArg (· ≫ d) LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq).trans hd₁)
  have hlong : stdSimplex.δ (1 : Fin 3) ≫ sq.lift = u := by
    rw [← hornFirst_face, Category.assoc, sq.fac_left, hd₀]
  have hlast : stdSimplex.δ (0 : Fin 3) ≫ sq.lift = v := by
    rw [← hornLast_face, Category.assoc, sq.fac_left, hd₁]
  let w := stdSimplex.δ (2 : Fin 3) ≫ sq.lift
  have hw : w ≫ p = stdSimplex.σ (0 : Fin 1) ≫ a := by
    rw [Category.assoc, sq.fac_right, ← Category.assoc, degenerate_firstFace, Category.assoc, ha]
  have hwC : IsCartesianEdge p w := by
    apply (hp.isCartesianEdge_first_iff_long sq.lift (hlast.symm ▸ hV)).2
    exact hlong.symm ▸ hU
  let ww := pullback.lift w (stdSimplex.σ (0 : Fin 1)) hw
  let W := pullback p a
  let : InnerFibration p := hp.innerFibration
  let : W.Quasicategory := quasicategory_of_innerFibration (pullback.snd p a)
  have he (i : Fin 2) : stdSimplex.δ i ≫ ww = if i = 0 then k else j := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst]
      by_cases hi : i = 0
      · subst i
        rw [ite_eq_left rfl, hk, ← hlast]
        dsimp only [w]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        decide
      · have hi' : i = 1 := by omega
        subst i
        rw [ite_eq_right one_ne_zero, hj, ← hlong]
        dsimp only [w]
        rw [← Category.assoc, ← Category.assoc]
        congr 1
        decide
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let t : Edge (SSet.yonedaEquiv j) (SSet.yonedaEquiv k) :=
    ⟨SSet.yonedaEquiv ww, by
      change W.δ 1 (SSet.yonedaEquiv ww) = SSet.yonedaEquiv j
      rw [← stdSimplex.yonedaEquiv_δ_comp, he, ite_eq_right one_ne_zero], by
      change W.δ 0 (SSet.yonedaEquiv ww) = SSet.yonedaEquiv k
      rw [← stdSimplex.yonedaEquiv_δ_comp, he, ite_eq_left rfl]⟩
  have hT : IsCartesianEdge (pullback.snd p a) (SSet.yonedaEquiv.symm t.edge) := by
    change IsCartesianEdge (pullback.snd p a) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv ww))
    rw [Equiv.symm_apply_apply]
    apply HigherToposTheory.isCartesianEdge_of_isPullback (IsPullback.of_hasPullback p a) ww
    rwa [pullback.lift_fst]
  let i := (HigherToposTheory.isCartesianEdge_iff_isIso_homMk_of_isTerminal
    (pullback.snd p a) stdSimplex.isTerminalObj₀ t).1 hT
  exact ⟨asIso (HomotopyCategory.homMk t)⟩


set_option backward.isDefEq.respectTransparency false in
private theorem fixedTarget_arrow {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    arrowVertexEquiv C (SSet.yonedaEquiv
      (SSet.const (overcategoryVertex e) ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫
        pullback.fst (arrowEndpoint C 1) (pointClass y))) = edgeSimplex e := by
  let D := pointClass y
  let j := pointClass (overcategoryVertex e)
  let g := j ≫ fatOvercategoryComparison D
  let v := j ≫ overcategoryToFixedTargetArrowFiber D ≫ pullback.fst (arrowEndpoint C 1) D
  rw [show _ = arrowVertexEquiv C (SSet.yonedaEquiv v) from rfl]
  conv_lhs => rw [← curry_uncurry v, arrowVertexEquiv_yonedaEquiv_curry]
  have hw : uncurry v =
      lift (lift (snd (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})) (stdSimplex.isTerminalObj₀.from _))
        (fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u})) ≫
        fatJoinCylinder Δ[0] Δ[0] ≫ (fatOvercategoryHomEquiv D Δ[0] g).val := by
    rw [show v = g ≫ (fatOvercategoryFixedTargetIso D).hom ≫
      pullback.fst (arrowEndpoint C 1) D from by
      dsimp only [v, g, overcategoryToFixedTargetArrowFiber]
      simp only [Category.assoc]]
    exact fatOvercategoryFixedTargetIso_hom_fst D g
  rw [hw, show (fatOvercategoryHomEquiv D Δ[0] g).val =
      fatJoinComparison (Δ[0] : SSet.{u}) Δ[0] ≫ joinExtension D j from
    fatOvercategoryHomEquiv_comparison D j]
  have hj : joinExtension D j = joinPointIso.hom ≫ edgeSimplex e := by
    change (simplicialOvercategoryHomEquiv D (Δ[0] : SSet.{u}) j).val = _
    rw [show j = SSet.yonedaEquiv.symm (overcategoryVertex e) from (SSet.yonedaEquiv_symm_zero _).symm,
      ← simplicialOvercategoryVertexEquiv_apply_val]
    exact simplicialOvercategoryVertexEquiv_overcategoryVertex e
  rw [hj, fatJoinCylinder_comparison_assoc]
  have hSquare := fatJoinCylinderComparison_comp_projection (Δ[0] : SSet.{u}) Δ[0]
  have hId : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u}) = 𝟙 Δ[0] :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  erw [hId, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hSquare
  change fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0] ≫ joinPointIso.hom =
      snd ((Δ[0] : SSet.{u}) ⊗ Δ[0]) Δ[1] at hSquare
  rw [← Category.assoc (fatJoinCylinderComparison (Δ[0] : SSet.{u}) Δ[0]), hSquare]
  rw [lift_snd_assoc, lift_fst_assoc, Category.id_comp]

private theorem endpoint_zero {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0 = pointClass x := by
  rw [edgeEndpointPoint_zero, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

private theorem endpoint_one {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1 = pointClass y := by
  rw [edgeEndpointPoint_one, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- An actual associated pullback functor, with endpoints named by the
typed edge. -/
def typedSlicePullback {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)) :
    pointSlice C y ⟶ pointSlice C x :=
  eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ≫ F ≫
    eqToHom (congrArg simplicialOvercategory (endpoint_zero f))

private theorem fixedTarget_fst_cast {C : SSet.{u}} {p p' : (Δ[0] : SSet.{u}) ⟶ C}
    (w : p = p') :
    eqToHom (congrArg fixedTargetArrowFiber w) ≫ pullback.fst (arrowEndpoint C 1) p' =
      pullback.fst (arrowEndpoint C 1) p := by
  subst p'
  rw [eqToHom_refl, Category.id_comp]

private theorem fixedTarget_cast {C : SSet.{u}} {p p' : (Δ[0] : SSet.{u}) ⟶ C}
    (w : p = p') :
    eqToHom (congrArg simplicialOvercategory w) ≫ overcategoryToFixedTargetArrowFiber p' =
      overcategoryToFixedTargetArrowFiber p ≫ eqToHom (congrArg fixedTargetArrowFiber w) := by
  subst p'
  simp

private theorem intervalEdge_first {K : SSet.{u}} (a : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ IntervalCorrespondence.intervalEdge a =
      SSet.const a ≫ IntervalCorrespondence.intervalFace K 0 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, SSet.comp_const, Category.comp_id]
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id,
      stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem intervalEdge_last {K : SSet.{u}} (a : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge a =
      SSet.const a ≫ IntervalCorrespondence.intervalFace K 1 := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, SSet.comp_const, Category.comp_id]
  · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, Category.comp_id,
      stdSimplex.δ_zero_eq_const, SSet.comp_const]

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Cartesian square with the original right and bottom sides computes the
value of any supplied associated pullback functor at the right side. The
isomorphism is in the original join-model source slice. -/
theorem typedSlicePullback_iso_of_cartesianSquare {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {x y x' y' : C _⦋0⦌} (f : Edge x y) (a : Edge y' y) (b : Edge x' x)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    {U : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hU : IsCartesianEdge (arrowEndpoint C 1) U)
    (hu : U ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    (hu₁ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ U)) = SSet.yonedaEquiv.symm a.edge)
    (hu₀ : arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ U)) = SSet.yonedaEquiv.symm b.edge) :
    Nonempty (HomotopyCategory.mk (overcategoryVertex b) ≅
      HomotopyCategory.mk ((typedSlicePullback f F).app (op ⦋0⦌) (overcategoryVertex a))) := by
  let p := arrowEndpoint C 1
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let q₀ := edgeEndpointPoint f₁ 0
  let q₁ := edgeEndpointPoint f₁ 1
  let M := slicePullbackCorrespondence f₁
  obtain ⟨H, hH⟩ := hF
  let t := pointClass (overcategoryVertex a) ≫ eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)
  let s := pointClass (overcategoryVertex b)
  let c := SSet.yonedaEquiv t
  let H₀ := IntervalCorrespondence.intervalEdge c ≫ H.hom
  let V := H₀ ≫ pullback.fst p f₁
  let j := s ≫ overcategoryToFixedTargetArrowFiber (pointClass x)
  let k := pointClass (overcategoryVertex a) ≫ typedSlicePullback f F ≫
    overcategoryToFixedTargetArrowFiber (pointClass x)
  have hproj : V ≫ p = f₁ := by
    dsimp only [V]
    rw [Category.assoc, pullback.condition]
    exact (congrArg (· ≫ f₁) (H.edge_over c)).trans (Category.id_comp _)
  have hCart : IsCartesianEdge p V :=
    (hC.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback p f₁) H₀).1 (hH c)
  have hcast (i : Fin 2) :
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ i).inv ≫
          pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p f₁ =
        pullback.fst p (edgeEndpointPoint f₁ i) := by
    change (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ i).inv ≫
      pullback.fst (pullback.snd p f₁) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.fst p f₁ = _
    rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
  have hc : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ _) = t := by
    rw [← SSet.yonedaEquiv_symm_zero]
    exact Equiv.symm_apply_apply _ _
  have hEnd₁ : stdSimplex.δ (0 : Fin 2) ≫ H₀ = t ≫ M.targetInclusion := by
    dsimp only [H₀]
    rw [← Category.assoc, intervalEdge_last, Category.assoc, H.atTarget, hc]
  have hEnd₀ : stdSimplex.δ (1 : Fin 2) ≫ H₀ = t ≫ F ≫ M.sourceInclusion := by
    dsimp only [H₀]
    rw [← Category.assoc, intervalEdge_first, Category.assoc, H.atSource, hc]
  have hv₁ : stdSimplex.δ (0 : Fin 2) ≫ V =
      pointClass (overcategoryVertex a) ≫ overcategoryToFixedTargetArrowFiber (pointClass y) ≫
        pullback.fst p (pointClass y) := by
    dsimp only [V]
    rw [← Category.assoc, hEnd₁]
    change t ≫ overcategoryToFixedTargetArrowFiber q₁ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 1).inv ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ pullback.fst p f₁ = _
    erw [hcast]
    have w :
        eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ≫
          overcategoryToFixedTargetArrowFiber q₁ ≫ pullback.fst p q₁ =
        overcategoryToFixedTargetArrowFiber (pointClass y) ≫ pullback.fst p (pointClass y) := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_one f).symm, Category.assoc,
        fixedTarget_fst_cast (endpoint_one f).symm]
    exact (Category.assoc _ _ _).trans (congrArg (pointClass (overcategoryVertex a) ≫ ·) w)
  have hv₀ : stdSimplex.δ (1 : Fin 2) ≫ V = k ≫ pullback.fst p (pointClass x) := by
    dsimp only [V]
    rw [← Category.assoc, hEnd₀]
    change t ≫ (F ≫ overcategoryToFixedTargetArrowFiber q₀ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 0).inv ≫
        pullback.fst M.projection (SSet.const (stdSimplex.obj₀Equiv.symm 0))) ≫ pullback.fst p f₁ = _
    simp only [Category.assoc]
    erw [hcast]
    have w :
        eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) ≫
          overcategoryToFixedTargetArrowFiber (pointClass x) ≫ pullback.fst p (pointClass x) =
        overcategoryToFixedTargetArrowFiber q₀ ≫ pullback.fst p q₀ := by
      rw [← Category.assoc, fixedTarget_cast (endpoint_zero f), Category.assoc,
        fixedTarget_fst_cast (endpoint_zero f)]
    dsimp only [k, typedSlicePullback, t]
    simpa only [Category.assoc] using congrArg
      (fun a' ↦ pointClass (overcategoryVertex a) ≫
        eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm) ≫ F ≫ a') w.symm
  have hU₀ : j ≫ pullback.fst p (pointClass x) = stdSimplex.δ (1 : Fin 2) ≫ U := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv C).injective
    exact (fixedTarget_arrow b).trans hu₀.symm
  have hTgt : stdSimplex.δ (0 : Fin 2) ≫ U = stdSimplex.δ (0 : Fin 2) ≫ V := by
    apply SSet.yonedaEquiv.injective
    apply (arrowVertexEquiv C).injective
    rw [hu₁, hv₁]
    exact (fixedTarget_arrow a).symm
  obtain ⟨i⟩ := exists_cartesianLiftSourceIso hC hU hCart hTgt hu hproj
    (by rw [f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]) j k hU₀ hv₀.symm
  have hQ := categoricalEquivalences_overcategoryToFixedTargetArrowFiber (pointClass x)
  let u := overcategoryToFixedTargetArrowFiber (pointClass x)
  let : (mapHomotopyCategory u).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences u hQ).isEquivalence_mapHomotopyCategory
  let FF := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory u)
  refine ⟨FF.preimageIso ?_⟩
  change HomotopyCategory.mk (u.app (op ⦋0⦌) (overcategoryVertex b)) ≅
    HomotopyCategory.mk (u.app (op ⦋0⦌) ((typedSlicePullback f F).app (op ⦋0⦌) (overcategoryVertex a)))
  have hj' : SSet.yonedaEquiv j = u.app (op ⦋0⦌) (overcategoryVertex b) := by
    dsimp only [j, s, pointClass, u]
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  have hk' : SSet.yonedaEquiv k =
      u.app (op ⦋0⦌) ((typedSlicePullback f F).app (op ⦋0⦌) (overcategoryVertex a)) := by
    dsimp only [k, pointClass, u]
    rw [← Category.assoc, SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  rwa [hj', hk'] at i

set_option backward.isDefEq.respectTransparency false in
/-- The associated pullback on the original slice preserves every existing limit. -/
theorem typedSlicePullback_preservesLimits {C : SSet.{u}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) {x y : C _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F)
    {K : SSet.{u}} (q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ pointSlice C y)
    (hq : IsLimitDiagram q) : IsLimitDiagram (q ≫ typedSlicePullback f F) := by
  let e := SSet.yonedaEquiv.symm f.edge
  let M := slicePullbackCorrespondence e
  let pb := IsPullback.of_hasPullback (arrowEndpoint C 1) e
  have hc : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hC
  have hd : IsCocartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback pb)
      (isCocartesianFibration_arrowEndpoint_one C)
  obtain ⟨G, hG⟩ := M.exists_isAssociatedLeft hd
  have hAdj : IsQuasicategoryLeftAdjoint G F :=
    ⟨{ toIntervalCorrespondence := M
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hc
       cocartesian := hd }, hG, hF⟩
  let I := eqToIso (congrArg simplicialOvercategory (endpoint_one f).symm)
  let J := eqToIso (congrArg simplicialOvercategory (endpoint_zero f))
  have hq' := (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso I.hom) q).2 hq
  have hq'' := hAdj.isLimitDiagram_comp _ hq'
  have hq''' := (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso J.hom) _).2 hq''
  simpa only [typedSlicePullback, I, J, eqToIso.hom, Category.assoc] using hq'''

set_option backward.isDefEq.respectTransparency false in
theorem typedSlicePullback_isLeftExact {C : SSet.{max (v + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{v,w} C) (hCart : IsCartesianFibration (arrowEndpoint C 1))
    {x y : C _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    IsLeftExact (typedSlicePullback f F) := by
  have hY : AdmitsFiniteColimits (pointSlice C y).op := by
    apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
    intro K _ p
    let : FunctorToTypes.Small.{v} K := fun _ ↦ inferInstance
    obtain ⟨q, hp, hq⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).2
      (isPresentable_pointSlice hC y)).exists_limitDiagram p
    let u := simplicialOvercategoryVertexEquiv p
    let a := u.symm ⟨q, hp⟩
    refine ⟨a, (isInfinityLimit_iff_isLimitDiagram p a).2 ?_⟩
    have he : (u a).val = q := congrArg Subtype.val (u.apply_symm_apply ⟨q, hp⟩)
    exact he.symm ▸ hq
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hY _).2
    (fun _ _ q hq ↦ typedSlicePullback_preservesLimits hCart f F hF q hq)


set_option backward.isDefEq.respectTransparency false in
/-- Small universal colimits imply preservation of the ambient small
colimit diagrams by the associated pullback on the original slices. -/
theorem typedSlicePullback_preservesSmallColimits {C : SSet.{u}} [C.Quasicategory]
    (hC : HasSmallUniversalColimits.{u,v} C) {x y : C _⦋0⦌} (f : Edge x y)
    (F : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0))
    (hF : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight F) :
    PresheafAmbient.PreservesSmallColimits.{v} (typedSlicePullback f F) := by
  intro K _ q hq
  let I := eqToIso (congrArg simplicialOvercategory (endpoint_one f).symm)
  let J := eqToIso (congrArg simplicialOvercategory (endpoint_zero f))
  have hq' := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso I.hom) q).2 hq
  have hq'' := (hasUniversalColimitsOfShape_iff_slicePullback.1 (hC K)).2
    (SSet.yonedaEquiv.symm f.edge) F hF _ hq'
  have hq''' := (isColimitDiagram_comp_iff_of_categoricalEquivalences
    (categoricalEquivalences.of_isIso J.hom) _).2 hq''
  simpa only [typedSlicePullback, I, J, eqToIso.hom, Category.assoc] using hq'''


end

end HigherToposTheory.RelativeHomotopyBoundary
