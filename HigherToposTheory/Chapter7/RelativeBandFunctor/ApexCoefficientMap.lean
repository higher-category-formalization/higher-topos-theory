module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.BandIdentityProjection
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ConeBaseChange
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-! # Coefficient maps out of the apex of a sphere cone -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

/-- Project sphere truncation into the base and postcompose with a coefficient map. -/
private def apexCoefficientMap {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ} {x : X _⦋0⦌}
    (D : SphereHomotopyGroupData hX m x) {A : X.HomotopyCategory}
    (β : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk D.t) ⟶ A)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    HomotopyCategory.mk (limitConeApex q) ⟶ A :=
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let eqApex := projection_cotensorEvaluation_eq_limitConeApex D.q D.hq (boundaryLastVertex (m + 1))
  (limitConeApexIso hq hlim D.hq D.hlim).hom ≫
    eqToHom (congrArg HomotopyCategory.mk eqApex.symm) ≫ J.map (homMk D.τ) ≫ β

set_option backward.isDefEq.respectTransparency false in
private theorem apexCoefficientMap_eq_projectedTruncation {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ} {x : X _⦋0⦌}
    (D : SphereHomotopyGroupData hX m x) {A : X.HomotopyCategory}
    (β : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk D.t) ⟶ A)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let eqApex := projection_cotensorEvaluation_eq_limitConeApex q hq (boundaryLastVertex (m + 1))
    eqToHom (congrArg HomotopyCategory.mk eqApex) ≫ apexCoefficientMap D β hq hlim =
      J.map (homMk (D.transportedTruncation hq hlim)) ≫ β := by
  intro J eqApex
  have h := map_sphereTransportedTruncation D hq hlim
  change J.map (homMk (D.transportedTruncation hq hlim)) = _ at h
  rw [h]
  simp only [apexCoefficientMap, Category.assoc]

private theorem limitConeApexIso_comp_apexCoefficientMap {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ} {x : X _⦋0⦌}
    (D : SphereHomotopyGroupData hX m x) {A : X.HomotopyCategory}
    (β : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))).obj (HomotopyCategory.mk D.t) ⟶ A)
    {q₀ q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const x) (hlim₀ : IsLimitDiagram q₀)
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const x) (hlim₁ : IsLimitDiagram q₁) :
    (limitConeApexIso hq₀ hlim₀ hq₁ hlim₁).hom ≫ apexCoefficientMap D β hq₁ hlim₁ =
      apexCoefficientMap D β hq₀ hlim₀ := by
  dsimp only [apexCoefficientMap]
  rw [← Category.assoc, limitConeApexIso_trans]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fixed-band identity is the literal equality of the two coefficient maps on the
apex of the source sphere cone. -/
private theorem inducedSliceEndOfBanding_eq_id_iff_apexCoefficientMap {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K' x' : X _⦋0⦌}
    (hKconn : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) K')
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    [GrpObj (HomotopyCategory.mk A.val)]
    {qK' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqK' : simplicialJoinInr _ _ ≫ qK' = coprod.desc (SSet.const K') (SSet.const A.val))
    (hlimK' : IsLimitDiagram qK')
    {πK₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) K'}
    {πK₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK')) A.val}
    (hK₁' : SSet.yonedaEquiv.symm πK₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK')
    (hK₂' : SSet.yonedaEquiv.symm πK₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK')
    {qx' : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqx' : simplicialJoinInr _ _ ≫ qx' = coprod.desc (SSet.const x') (SSet.const A.val))
    (hlimx' : IsLimitDiagram qx')
    {πx₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) x'}
    {πx₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx')) A.val}
    (hx₁' : SSet.yonedaEquiv.symm πx₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx')
    (hx₂' : SSet.yonedaEquiv.symm πx₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx')
    (bK' : GerbeBanding hX m K' A hqK' hlimK' hK₁' hK₂')
    (bx' : GerbeBanding hX m x' A hqx' hlimx' hx₁' hx₂')
    (f' : HomotopyCategory.mk K' ⟶ HomotopyCategory.mk x')
    {e' : Edge K' x'} (he' : homMk e' = f')
    (P' : SlicePullback (SSet.const K') (SSet.const x') (SSet.yonedaEquiv.symm e'.edge))
    {Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ' : simplicialJoinInr _ _ ≫ Q' = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e'))
    (hlim' : IsLimitDiagram Q')
    (hlim₀' : IsLimitDiagram (Q' ≫ arrowEndpoint X 0))
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1)) :
    let j_K := simplicialOvercategoryProjection (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let j_x := simplicialOvercategoryProjection (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let J_K := SSet.mapHomotopyCategory j_K
    let J_x := SSet.mapHomotopyCategory j_x
    let β_K := J_K.map bK'.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫ homMk πK₂'
    let β_x := J_x.map bx'.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂'
    inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' = 𝟙 _ ↔
      homMk (sphereCotensorApexEdge Q') ≫
          apexCoefficientMap bx'.piData β_x (sphereCotensorArrowCone_base_one hQ') hlim₁' =
        apexCoefficientMap bK'.piData β_K (sphereCotensorArrowCone_base_zero hQ') hlim₀' := by
  intro j_K j_x J_K J_x β_K β_x
  refine (inducedSliceEndOfBanding_eq_id_iff_cotensor_projection hX hKconn A hqK' hlimK' hK₁' hK₂'
    hqx' hlimx' hx₁' hx₂' bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁').trans ?_
  let hq_K := sphereCotensorArrowCone_base_zero hQ'
  let hq_x := sphereCotensorArrowCone_base_one hQ'
  let e_K := eqToIso (congrArg HomotopyCategory.mk
    (projection_cotensorEvaluation_eq_limitConeApex (Q' ≫ arrowEndpoint X 0) hq_K
      (boundaryLastVertex (m + 1))))
  let e_x := eqToIso (congrArg HomotopyCategory.mk
    (projection_cotensorEvaluation_eq_limitConeApex (Q' ≫ arrowEndpoint X 1) hq_x
      (boundaryLastVertex (m + 1))))
  let u_K := apexCoefficientMap bK'.piData β_K hq_K hlim₀'
  let u_x := apexCoefficientMap bx'.piData β_x hq_x hlim₁'
  let w := homMk (sphereCotensorApexEdge Q')
  have hK : e_K.hom ≫ u_K = J_K.map (homMk (bK'.piData.transportedTruncation hq_K hlim₀')) ≫ β_K :=
    apexCoefficientMap_eq_projectedTruncation bK'.piData β_K hq_K hlim₀'
  have hx : u_x = e_x.inv ≫ J_x.map (homMk (bx'.piData.transportedTruncation hq_x hlim₁')) ≫ β_x :=
    e_x.eq_inv_comp.mpr (apexCoefficientMap_eq_projectedTruncation bx'.piData β_x hq_x hlim₁')
  let p_K := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫ homMk πK₂'
  let p_x := eqToHom (congrArg HomotopyCategory.mk
    (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂'
  change e_K.hom ≫ w ≫ e_x.inv ≫
        J_x.map (homMk (bx'.piData.transportedTruncation hq_x hlim₁') ≫ bx'.iso.hom) ≫ p_x =
      J_K.map (homMk (bK'.piData.transportedTruncation hq_K hlim₀') ≫ bK'.iso.hom) ≫ p_K ↔
    w ≫ u_x = u_K
  simp only [J_K.map_comp, J_x.map_comp, Category.assoc]
  change e_K.hom ≫ w ≫ e_x.inv ≫ J_x.map (homMk (bx'.piData.transportedTruncation hq_x hlim₁')) ≫ β_x =
    J_K.map (homMk (bK'.piData.transportedTruncation hq_K hlim₀')) ≫ β_K ↔ w ≫ u_x = u_K
  rw [← hK, ← hx]
  exact (cancel_epi e_K.hom)


end

end HigherToposTheory.RelativeBandFunctor
