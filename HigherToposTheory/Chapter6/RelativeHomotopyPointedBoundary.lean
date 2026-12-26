module

import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianSquare
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianMate
import all HigherToposTheory.Chapter6.SlicePullbackComparison
import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter5.FactorizationHelpers
import all HigherToposTheory.Chapter6.OriginalHemisphereCartesianComparison
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter6.RelativeHomotopyBoundaryComparison
import HigherToposTheory.Chapter6.SphereHomotopyGroups

/-!
# The constant sphere in the geometric relative homotopy boundary

For HTT Remark 6.5.1.5, a common marked Cartesian family compares the constant lower lift
with the pullback of the constant sphere. The chosen Cartesian source triangles determine
the two endpoint comparisons. Reflecting the resulting square through the original source
unit identifies the pointed source of the boundary.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.RelativeHomotopyBoundary

open IntervalCorrespondence

universe u

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private abbrev markStart : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
private abbrev markEnd : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The comparison of two Cartesian families is natural along their common mark.
Uniqueness identifies its two components with the prescribed source triangles. -/
theorem CartesianLiftSourceTriangle.mark_natural
    {E S : SSet.{u}} {p : E ⟶ S} (hp : IsCartesianFibration p)
    (f : (Δ[1] : SSet.{u}) ⟶ S)
    {a : (Δ[0] : SSet.{u}) ⟶ S} (ha : edgeEndpointPoint f 0 = a)
    (H H' : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ E)
    (hOver : H ≫ p = snd _ _ ≫ f) (hOver' : H' ≫ p = snd _ _ ≫ f)
    (hTarget : intervalFace _ 1 ≫ H = intervalFace _ 1 ≫ H')
    (hCart : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ H))
    (hCart' : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, IsCartesianEdge p (intervalEdge x ≫ H'))
    {a₀ a₁ b₀ b₁ : (Δ[0] : SSet.{u}) ⟶ pullback p a}
    (s : Edge (SSet.yonedaEquiv a₀) (SSet.yonedaEquiv a₁))
    (r : Edge (SSet.yonedaEquiv b₀) (SSet.yonedaEquiv b₁))
    (hs : intervalFace _ 0 ≫ H = SSet.yonedaEquiv.symm s.edge ≫
      pullback.fst p a)
    (hr : intervalFace _ 0 ≫ H' = SSet.yonedaEquiv.symm r.edge ≫
      pullback.fst p a)
    (T₀ : CartesianLiftSourceTriangle p (intervalEdge markStart ≫ H) (intervalEdge markStart ≫ H') f a₀ b₀)
    (T₁ : CartesianLiftSourceTriangle p (intervalEdge markEnd ≫ H) (intervalEdge markEnd ≫ H') f a₁ b₁) :
    homMk s ≫ homMk T₁.edge = homMk T₀.edge ≫ homMk r := by
  subst a
  let K : SSet.{u} := Δ[1]
  let B := pullback p (edgeEndpointPoint f 0)
  let ι := pullback.fst p (edgeEndpointPoint f 0)
  let : InnerFibration p := hp.innerFibration
  let : B.Quasicategory := quasicategory_of_innerFibration (pullback.snd p (edgeEndpointPoint f 0))
  obtain ⟨t, T, ht₁, ht₀, htp, hT, hT₀, hT₁, hIso⟩ :=
    exists_fiberPullbackComparison hp f H H' hOver hOver' hTarget hCart'
  have hS : intervalFace K 0 ≫ T = SSet.yonedaEquiv.symm s.edge := by
    apply pullback.hom_ext
    · exact hT₀.trans hs
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hR : intervalFace K 1 ≫ T = SSet.yonedaEquiv.symm r.edge := by
    apply pullback.hom_ext
    · exact hT₁.trans hr
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have eval_face (v : K _⦋0⦌) (j : Fin 3) :
      stdSimplex.δ j ≫ (t ≫ evalAtVertex v E) =
        intervalEdge v ≫ uncurry (stdSimplex.δ j ≫ t) := by
    rw [← Category.assoc, comp_evalAtVertex]
  have eval_base (v : K _⦋0⦌) : (t ≫ evalAtVertex v E) ≫ p = stdSimplex.σ 0 ≫ f := by
    rw [Category.assoc, ← ihom_map_comp_evalAtVertex, ← Category.assoc, htp,
      Category.assoc, comp_evalAtVertex, uncurry_curry, lift_snd_assoc, Category.id_comp]
  have hCorner (j k : Fin 2) : stdSimplex.δ j ≫ intervalEdge (stdSimplex.obj₀Equiv.symm k) =
      stdSimplex.δ k.rev ≫ intervalFace K j.rev := by
    apply CartesianMonoidalCategory.hom_ext <;>
      fin_cases j <;> fin_cases k <;>
      simp [intervalEdge, intervalFace, K, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
        SSet.comp_const]
  have hFirst₀ : stdSimplex.δ (1 : Fin 2) ≫ intervalEdge markStart ≫ T = a₀ := by
    rw [← Category.assoc, hCorner]
    change stdSimplex.δ (1 : Fin 2) ≫ intervalFace K 0 ≫ T = a₀
    rw [hS, s.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hFirst₁ : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge markStart ≫ T = b₀ := by
    rw [← Category.assoc, hCorner]
    change stdSimplex.δ (1 : Fin 2) ≫ intervalFace K 1 ≫ T = b₀
    rw [hR, r.δ_one_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hLast₀ : stdSimplex.δ (1 : Fin 2) ≫ intervalEdge markEnd ≫ T = a₁ := by
    rw [← Category.assoc, hCorner]
    change stdSimplex.δ (0 : Fin 2) ≫ intervalFace K 0 ≫ T = a₁
    rw [hS, s.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply]
  have hLast₁ : stdSimplex.δ (0 : Fin 2) ≫ intervalEdge markEnd ≫ T = b₁ := by
    rw [← Category.assoc, hCorner]
    change stdSimplex.δ (0 : Fin 2) ≫ intervalFace K 1 ≫ T = b₁
    rw [hR, r.δ_zero_yonedaEquiv_symm, Equiv.symm_apply_apply]
  let c₀ : Edge (SSet.yonedaEquiv a₀) (SSet.yonedaEquiv b₀) :=
    ⟨SSet.yonedaEquiv (intervalEdge markStart ≫ T),
      by
        change B.δ (1 : Fin 2) (SSet.yonedaEquiv (intervalEdge markStart ≫ T)) = SSet.yonedaEquiv a₀
        rw [← stdSimplex.yonedaEquiv_δ_comp, hFirst₀],
      by
        change B.δ (0 : Fin 2) (SSet.yonedaEquiv (intervalEdge markStart ≫ T)) = SSet.yonedaEquiv b₀
        rw [← stdSimplex.yonedaEquiv_δ_comp, hFirst₁]⟩
  let c₁ : Edge (SSet.yonedaEquiv a₁) (SSet.yonedaEquiv b₁) :=
    ⟨SSet.yonedaEquiv (intervalEdge markEnd ≫ T),
      by
        change B.δ (1 : Fin 2) (SSet.yonedaEquiv (intervalEdge markEnd ≫ T)) = SSet.yonedaEquiv a₁
        rw [← stdSimplex.yonedaEquiv_δ_comp, hLast₀],
      by
        change B.δ (0 : Fin 2) (SSet.yonedaEquiv (intervalEdge markEnd ≫ T)) = SSet.yonedaEquiv b₁
        rw [← stdSimplex.yonedaEquiv_δ_comp, hLast₁]⟩
  have edge₀ : SSet.yonedaEquiv.symm c₀.edge = intervalEdge markStart ≫ T := Equiv.symm_apply_apply _ _
  have edge₁ : SSet.yonedaEquiv.symm c₁.edge = intervalEdge markEnd ≫ T := Equiv.symm_apply_apply _ _
  have iso₀ : IsIso (homMk c₀) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (intervalEdge markStart ≫ T))) c₀ rfl ((hIso markStart).2 (hCart markStart))
  have iso₁ : IsIso (homMk c₁) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (intervalEdge markEnd ≫ T))) c₁ rfl ((hIso markEnd).2 (hCart markEnd))
  let C₀ : CartesianLiftSourceTriangle p (intervalEdge markStart ≫ H) (intervalEdge markStart ≫ H') f a₀ b₀ :=
    ⟨t ≫ evalAtVertex markStart E, by rw [eval_face, ht₁, uncurry_curry],
      by rw [eval_face, ht₀, uncurry_curry], eval_base markStart, c₀,
      by rw [edge₀, Category.assoc, hT, eval_face], iso₀⟩
  let C₁ : CartesianLiftSourceTriangle p (intervalEdge markEnd ≫ H) (intervalEdge markEnd ≫ H') f a₁ b₁ :=
    ⟨t ≫ evalAtVertex markEnd E, by rw [eval_face, ht₁, uncurry_curry],
      by rw [eval_face, ht₀, uncurry_curry], eval_base markEnd, c₁,
      by rw [edge₁, Category.assoc, hT, eval_face], iso₁⟩
  rw [T₀.edge_homMk_eq hp (hCart' markStart) C₀, T₁.edge_homMk_eq hp (hCart' markEnd) C₁]
  exact homMk_square_comm T s c₁ c₀ r hS edge₁.symm edge₀.symm hR

section PullbackMark

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}

private abbrev targetCast (f : Edge x y) :
    pointSlice C y ⟶ simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) :=
  eqToHom (congrArg simplicialOvercategory (endpoint_one f).symm)

private abbrev pullbackMark (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁) :
    (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  (SSet.yonedaEquiv.symm (m.map (targetCast f)).edge ▷ (Δ[1] : SSet.{u})) ≫ H.hom ≫
    pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMark_over (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁) :
    pullbackMark F H m ≫ arrowEndpoint C 1 =
      snd (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u}) ≫ SSet.yonedaEquiv.symm f.edge := by
  let v := SSet.yonedaEquiv.symm (m.map (targetCast f)).edge
  let f₁ := SSet.yonedaEquiv.symm f.edge
  have h : (H.hom ≫ pullback.fst (arrowEndpoint C 1) f₁) ≫ arrowEndpoint C 1 =
      snd _ _ ≫ f₁ := by
    rw [Category.assoc, pullback.condition]
    change H.hom ≫ (pullbackInterval f).projection ≫ f₁ = _
    rw [← Category.assoc, H.over]
  change ((v ▷ (Δ[1] : SSet.{u})) ≫ H.hom ≫ pullback.fst (arrowEndpoint C 1) f₁) ≫
      arrowEndpoint C 1 = _
  rw [Category.assoc, h, whiskerRight_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMark_source (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁) :
    intervalFace (Δ[1] : SSet.{u}) 0 ≫ pullbackMark F H m =
      SSet.yonedaEquiv.symm (m.map (typedSlicePullback f F ≫ fixedTargetMap x)).edge ≫
        pullback.fst (arrowEndpoint C 1) (pointClass x) := by
  let f₁ := SSet.yonedaEquiv.symm f.edge
  let q₀ := edgeEndpointPoint f₁ 0
  let p := arrowEndpoint C 1
  let v := SSet.yonedaEquiv.symm (m.map (targetCast f)).edge
  have hWhisker : intervalFace _ 0 ≫ (v ▷ (Δ[1] : SSet.{u})) = v ≫ intervalFace _ 0 := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  have hI : (pullbackInterval f).sourceInclusion ≫ pullback.fst p f₁ =
      overcategoryToFixedTargetArrowFiber q₀ ≫ pullback.fst p q₀ := by
    change (overcategoryToFixedTargetArrowFiber q₀ ≫
      (SimplicialCorrespondence.edgeEndpointFiberIso p f₁ 0).inv) ≫
        pullback.fst _ _ ≫ pullback.fst p f₁ = _
    rw [Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc]
  have hCast : eqToHom (congrArg simplicialOvercategory (endpoint_zero f)) ≫
      fixedTargetMap x ≫ pullback.fst p (pointClass x) =
        overcategoryToFixedTargetArrowFiber q₀ ≫ pullback.fst p q₀ := by
    rw [← Category.assoc, fixedTarget_cast (endpoint_zero f), Category.assoc,
      fixedTarget_fst_cast (endpoint_zero f)]
  change intervalFace _ 0 ≫ (v ▷ (Δ[1] : SSet.{u})) ≫ H.hom ≫ pullback.fst p f₁ = _
  rw [← Category.assoc (intervalFace _ 0), hWhisker, Category.assoc, reassoc_of% H.atSource]
  change v ≫ F ≫ ((pullbackInterval f).sourceInclusion ≫ pullback.fst p f₁) = _
  rw [hI, ← hCast]
  simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, v, typedSlicePullback, Category.assoc,
    targetCast, p]

private theorem pullbackMark_component (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    intervalEdge v ≫ pullbackMark F H m =
      intervalEdge ((SSet.yonedaEquiv.symm (m.map (targetCast f)).edge).app (op ⦋0⦌) v) ≫
        H.hom ≫ pullback.fst (arrowEndpoint C 1) (SSet.yonedaEquiv.symm f.edge) := by
  rw [pullbackMark, ← Category.assoc (intervalEdge v)]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackMark_cart
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection (intervalEdge c ≫ H.hom))
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁)
    (v : (Δ[1] : SSet.{u}) _⦋0⦌) :
    IsCartesianEdge (arrowEndpoint C 1) (intervalEdge v ≫ pullbackMark F H m) := by
  let v' := (SSet.yonedaEquiv.symm (m.map (targetCast f)).edge).app (op ⦋0⦌) v
  have h := (hp.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1)
    (SSet.yonedaEquiv.symm f.edge)) (intervalEdge v' ≫ H.hom)).1 (hH v')
  simpa only [pullbackMark_component, Category.assoc, v'] using h

private theorem pullbackMark_component_face
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} (m : Edge a₀ a₁) (j : Fin 2) :
    intervalEdge (stdSimplex.obj₀Equiv.symm j) ≫ pullbackMark F H m =
      pullbackCylinderComponent f F H (if j = 0 then a₀ else a₁) := by
  have appCorner : (SSet.yonedaEquiv.symm (m.map (targetCast f)).edge).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm j) =
      (targetCast f).app (op ⦋0⦌) (if j = 0 then a₀ else a₁) := by
    fin_cases j
    · change edgeSource (edgeMap (m.map (targetCast f))) = (targetCast f).app (op ⦋0⦌) a₀
      exact edgeMap_source (m.map (targetCast f))
    · change edgeTarget (edgeMap (m.map (targetCast f))) = (targetCast f).app (op ⦋0⦌) a₁
      exact edgeMap_target (m.map (targetCast f))
  rw [pullbackMark_component, appCorner, pullbackCylinderComponent, SSet.const_comp,
    SSet.yonedaEquiv_const]

end PullbackMark

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
theorem OriginalCartesianSourceClass.mark_natural
    {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {f : Edge x y}
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection (intervalEdge c ≫ H.hom))
    {a₀ a₁ : (pointSlice C y) _⦋0⦌} {b₀ b₁ : (pointSlice C x) _⦋0⦌}
    (m : Edge a₀ a₁) (s : Edge b₀ b₁)
    (U : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hU : U ≫ arrowEndpoint C 1 = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hTarget : intervalFace _ 1 ≫ U = intervalFace _ 1 ≫ pullbackMark F H m)
    (hSource : intervalFace _ 0 ≫ U =
      SSet.yonedaEquiv.symm (s.map (fixedTargetMap x)).edge ≫
        pullback.fst (arrowEndpoint C 1) (pointClass x))
    (hCart : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, IsCartesianEdge (arrowEndpoint C 1) (intervalEdge v ≫ U))
    (T₀ : OriginalCartesianSourceClass f F H a₀ b₀ (intervalEdge markStart ≫ U))
    (T₁ : OriginalCartesianSourceClass f F H a₁ b₁ (intervalEdge markEnd ≫ U)) :
    homMk s ≫ homMk T₁.edge = homMk T₀.edge ≫ homMk (m.map (typedSlicePullback f F)) := by
  let J := fixedTargetMap x
  let I := pullbackMark F H m
  let φ := typedSlicePullback f F
  have hv₀ : intervalEdge markStart ≫ I = pullbackCylinderComponent f F H a₀ := by
    exact pullbackMark_component_face F H m 0
  have hv₁ : intervalEdge markEnd ≫ I = pullbackCylinderComponent f F H a₁ := by
    simpa only [markEnd, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      pullbackMark_component_face F H m 1
  let W₀ : CartesianLiftSourceTriangle (arrowEndpoint C 1) (intervalEdge markStart ≫ U)
      (intervalEdge markStart ≫ I) (SSet.yonedaEquiv.symm f.edge)
      (pointClass b₀ ≫ J) (pointClass (φ.app _ a₀) ≫ J) :=
    { T₀.triangle with last := T₀.triangle.last.trans hv₀.symm }
  let W₁ : CartesianLiftSourceTriangle (arrowEndpoint C 1) (intervalEdge markEnd ≫ U)
      (intervalEdge markEnd ≫ I) (SSet.yonedaEquiv.symm f.edge)
      (pointClass b₁ ≫ J) (pointClass (φ.app _ a₁) ≫ J) :=
    { T₁.triangle with last := T₁.triangle.last.trans hv₁.symm }
  let s' := (s.map J).ofEq (fixedTargetPoint x b₀).symm (fixedTargetPoint x b₁).symm
  let m' := ((m.map φ).map J).ofEq (fixedTargetPoint x (φ.app _ a₀)).symm
    (fixedTargetPoint x (φ.app _ a₁)).symm
  have hs' : intervalFace _ 0 ≫ U =
      SSet.yonedaEquiv.symm s'.edge ≫ pullback.fst (arrowEndpoint C 1) (pointClass x) := hSource
  have hm' : intervalFace _ 0 ≫ I =
      SSet.yonedaEquiv.symm m'.edge ≫ pullback.fst (arrowEndpoint C 1) (pointClass x) := by
    have h := pullbackMark_source F H m
    change _ = SSet.yonedaEquiv.symm ((m.map φ).map J).edge ≫ _
    simpa only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, φ, J, I] using h
  have hNat := CartesianLiftSourceTriangle.mark_natural hp (SSet.yonedaEquiv.symm f.edge)
    (endpoint_zero f) U I hU (pullbackMark_over F H m) hTarget hCart
      (pullbackMark_cart hp F H hH m) s' m' hs' hm' W₀ W₁
  have uncast {D : SSet.{u}} {A₀ A₁ B₀ B₁ A₀' A₁' B₀' B₁' : D _⦋0⦌}
      (e : Edge A₀ A₁) (d : Edge B₀ B₁) (k₀ : Edge A₀' B₀') (k₁ : Edge A₁' B₁')
      (ha₀ : A₀' = A₀) (ha₁ : A₁' = A₁) (hb₀ : B₀' = B₀) (hb₁ : B₁' = B₁)
      (h : homMk (e.ofEq ha₀.symm ha₁.symm) ≫ homMk k₁ =
        homMk k₀ ≫ homMk (d.ofEq hb₀.symm hb₁.symm)) :
      homMk e ≫ homMk (k₁.ofEq ha₁ hb₁) = homMk (k₀.ofEq ha₀ hb₀) ≫ homMk d := by
    subst A₀' A₁' B₀' B₁'
    rw [show e.ofEq rfl rfl = e from Edge.ext rfl, show d.ofEq rfl rfl = d from Edge.ext rfl] at h
    rw [show k₀.ofEq rfl rfl = k₀ from Edge.ext rfl, show k₁.ofEq rfl rfl = k₁ from Edge.ext rfl]
    exact h
  let J₁ := mapHomotopyCategory J
  let : J₁.IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_overcategoryToFixedTargetArrowFiber (pointClass x))).isEquivalence_mapHomotopyCategory
  apply J₁.map_injective
  rw [J₁.map_comp, J₁.map_comp, T₀.edge_class, T₁.edge_class,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
  exact uncast (s.map J) ((m.map φ).map J) W₀.edge W₁.edge
    (fixedTargetPoint x b₀) (fixedTargetPoint x b₁)
    (fixedTargetPoint x (φ.app _ a₀)) (fixedTargetPoint x (φ.app _ a₁)) hNat

private abbrev sphereConstantPoint
    {C : SSet.{u}} {x : C _⦋0⦌} {n : ℕ} {τ : SphereTruncation x n} {κ : _}
    (hκ : IsConstantConeMorphism x τ.cone κ) :=
  (hκ.constantPoint (boundaryLastVertex n)).ofEq rfl
    (cotensorEvaluation_boundaryLastVertex hκ.inr_comp_target τ.evaluation_eq)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The Cartesian comparison in the original source unit identifies the constant
lower lift with the pulled-back constant sphere. Restriction preserves the resulting
point on the same reflected target. -/
theorem OriginalTriangleBoundary.pointed_source_of_cartesian_mark
    {C : SSet.{u}} [C.Quasicategory] {x y z : C _⦋0⦌}
    {f : Edge x y} {g : Edge y z} {h : Edge x z} {σ : Edge.CompStruct f g h} {i : ℕ}
    {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
    {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
    {υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i}
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (F : pullbackRightFunctor f) (H : pullbackRightCylinder f F)
    (hH : ∀ c, IsCartesianEdge (pullbackInterval f).projection (intervalEdge c ≫ H.hom))
    (B : OriginalTriangleBoundary σ τ P υ (typedSlicePullback f F))
    {a : (boundarySlice (triangleEdgeInSlice σ)) _⦋0⦌}
    (eId : HomotopyCategory.mk (overcategoryVertex (Edge.id x)) ≅
      HomotopyCategory.mk ((triangleBoundaryProjection σ).app (op ⦋0⦌) a))
    {κ : _}
    (hκ : IsConstantConeMorphism (overcategoryVertex g) τ.cone κ)
    (s : pointRepresentable a ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (hs : (s ≫ nativeBoundarySourceComparison (triangleEdgeInSlice σ) i τ P).left =
      (pointRepresentable a).hom ≫ (nativeBaseIso (triangleEdgeInSlice σ)).hom ≫
        hemisphereSourcePoint (triangleEdgeInSlice σ) i)
    (U : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hU : U ≫ arrowEndpoint C 1 = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
    (hTarget : intervalFace _ 1 ≫ U =
      intervalFace _ 1 ≫ pullbackMark F H ((sphereConstantPoint hκ).map (sphereSliceProjection g)))
    (hSource : intervalFace _ 0 ≫ U =
      SSet.yonedaEquiv.symm (((representedEdge s).map (triangleBoundaryProjection σ)).map (fixedTargetMap x)).edge ≫
        pullback.fst (arrowEndpoint C 1) (pointClass x))
    (hProduct : intervalEdge markEnd ≫ U = originalProductCartesianSquare σ P)
    (hCart : ∀ v : (Δ[1] : SSet.{u}) _⦋0⦌, IsCartesianEdge (arrowEndpoint C 1) (intervalEdge v ≫ U))
    (T₀ : OriginalCartesianSourceClass f F H
      ((sphereSliceProjection g).app _ (overcategoryVertex (Edge.id (overcategoryVertex g))))
      ((triangleBoundaryProjection σ).app _ a) (intervalEdge markStart ≫ U))
    (T₁ : OriginalCartesianSourceClass f F H
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      ((triangleBoundaryProjection σ).app _ (overcategoryVertex P.evaluation))
      (originalProductCartesianSquare σ P))
    (hB : B.comparison = T₁.edge) :
    let Q := triangleBoundaryProjection σ
    let φ := typedSlicePullback f F
    let eF := eId ≪≫ @asIso _ _ _ _ (homMk T₀.edge) T₀.isIso
    let sourcePoint := eF.hom ≫ homMk ((sphereConstantPoint hκ).map (sphereSliceProjection g ≫ φ)) ≫
      homMk (originalSphereUnit τ φ)
    (eId.hom ≫ homMk ((representedEdge s).map Q) ≫ homMk B.sourceUnit = sourcePoint) ∧
    sourcePoint ≫ homMk B.boundary =
      eId.hom ≫ homMk (triangleBoundaryTargetPoint (σ := σ) (υ := υ) a) ≫
        homMk (υ.unit.map Q) := by
  intro Q φ eF sourcePoint
  let T : OriginalCartesianSourceClass f F H
      ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))
      (Q.app _ (overcategoryVertex P.evaluation)) (intervalEdge markEnd ≫ U) :=
    { T₁ with triangle := { T₁.triangle with long := T₁.triangle.long.trans hProduct.symm } }
  have hMark := T₀.mark_natural hp F H hH ((sphereConstantPoint hκ).map (sphereSliceProjection g))
    ((representedEdge s).map Q) U hU hTarget hSource hCart T
  have hRaw : homMk ((representedEdge s).map Q) ≫ homMk B.comparison =
      homMk T₀.edge ≫ homMk ((sphereConstantPoint hκ).map (sphereSliceProjection g ≫ φ)) := by
    rw [hB]
    change homMk ((representedEdge s).map Q) ≫ homMk T.edge = _
    exact hMark
  have hPoint : eId.hom ≫ homMk ((representedEdge s).map Q) ≫ homMk B.sourceUnit = sourcePoint := by
    change _ = (eId.hom ≫ homMk T₀.edge) ≫
      homMk ((sphereConstantPoint hκ).map (sphereSliceProjection g ≫ φ)) ≫
        homMk (originalSphereUnit τ φ)
    rw [← HomotopyCategory.homMk_comp_homMk B.sourceUnitTriangle,
      ← Category.assoc (homMk ((representedEdge s).map Q)), hRaw]
    simp only [Category.assoc, φ]
  refine ⟨hPoint, ?_⟩
  have hPointTriangle := HomotopyCategory.homMk_comp_homMk
    (triangleBoundary_point_triangle (σ := σ) (P := P) (υ := υ) s hs).some
  change homMk ((representedEdge s).map Q) ≫ homMk (triangleBoundaryEdge σ i τ P υ) = _ at hPointTriangle
  rw [← hPoint, Category.assoc, Category.assoc, B.homMk_unitSquare,
    ← Category.assoc (homMk ((representedEdge s).map Q)), hPointTriangle]

end

end HigherToposTheory.RelativeHomotopyBoundary
