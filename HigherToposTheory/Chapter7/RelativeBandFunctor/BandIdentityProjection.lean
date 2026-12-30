module

import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent

/-! # Detecting the identity on a fixed band by its coefficient projection -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.ConnectiveSliceTruncatedDescent
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- A slice localization still detects equality of maps to a discrete coefficient after
forgetting to the base. -/
private theorem injective_comp_projected_zeroTruncation {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {x A : X _⦋0⦌} (hA : IsTruncatedObject 0 A)
    {s t : (sliceAt X x) _⦋0⦌} (τ : Edge s t)
    (hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)) :
    let F := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    Function.Injective (fun w : F.obj (HomotopyCategory.mk t) ⟶ HomotopyCategory.mk A ↦
      F.map (homMk τ) ≫ w) := by
  intro F
  let : (sliceAt X x).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨r, hr, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hX.connectivityAmbient.isCartesianFibration hX.connectivityAmbient.exists_isFinal x
  obtain ⟨adj⟩ := hr.nonempty_adjunction
  intro a b hab
  apply (adj.homEquiv (HomotopyCategory.mk t) (HomotopyCategory.mk A)).injective
  have h := congrArg (adj.homEquiv (HomotopyCategory.mk s) (HomotopyCategory.mk A)) hab
  change adj.homEquiv _ _ ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const x))).map (homMk τ) ≫ a) =
      adj.homEquiv _ _ ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const x))).map (homMk τ) ≫ b) at h
  rw [adj.homEquiv_naturality_left, adj.homEquiv_naturality_left] at h
  exact (((isLocalizationMorphism_zero_iff_bijective τ).1 hτ).2 _
    (isTruncatedObject_sliceRightAdjoint r hr 0 A hA)).injective h

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed-band endomorphism on an actual edge is the identity exactly when its
effect on the sphere group agrees with the source coefficient projection. -/
private theorem inducedSliceEndOfBanding_eq_id_iff_coefficient_projection {X : SSet.{u + 1}}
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
    let J_K := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let J_x := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x' : (Δ[0] : SSet.{u + 1}) ⟶ X))
    inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' =
        𝟙 _ ↔
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
            J_x.map bx'.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫
            homMk πx₂' =
          J_K.map bK'.iso.hom ≫
            eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫
            homMk πK₂' := by
  intro J_K J_x
  rw [inducedSliceEndOfBanding_eq_of_edge hX hKconn A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
    bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁']
  let W := HomotopyCategory.mk (overcategoryVertex πK₁')
  let θ := inducedSliceEndOfEdge hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂'
    bK' bx' P' hQ' hlim₀' hlim₁'
  let test := constantSliceRepresentableEquiv hqK' hlimK' hK₁' hK₂' W
  let π : J_K.obj W ⟶ HomotopyCategory.mk A.val :=
    eqToHom (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫
    homMk πK₂'
  have hId : test (𝟙 W) = π := by
    dsimp only [test]
    rw [constantSliceRepresentableEquiv_apply]
    change J_K.map (𝟙 W) ≫ π = π
    rw [J_K.map_id, Category.id_comp]
  have hθ : test θ = J_K.map bK'.iso.inv ≫
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' ≫
      J_x.map bx'.iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂' := by
    dsimp only [test]
    rw [constantSliceRepresentableEquiv_apply]
    exact sliceSourceHom_inducedSliceEndOfEdge_comp hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx'
      hx₁' hx₂' bK' bx' P' hQ' hlim₀' hlim₁'
  refine (test.injective.eq_iff.symm : θ = 𝟙 W ↔ test θ = test (𝟙 W)).trans ?_
  rw [hθ, hId]
  exact (J_K.mapIso bK'.iso).inv_comp_eq

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Test the identity on the band before sphere truncation on both faces of the
actual cotensor arrow cone. -/
private theorem inducedSliceEndOfBanding_eq_id_iff_cotensor_projection {X : SSet.{u + 1}}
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
    let τ_K := bK'.piData.transportedTruncation (sphereCotensorArrowCone_base_zero hQ') hlim₀'
    let τ_x := bx'.piData.transportedTruncation (sphereCotensorArrowCone_base_one hQ') hlim₁'
    let k := boundaryLastVertex (m + 1)
    let hK := projection_cotensorEvaluation_eq_limitConeApex (Q' ≫ arrowEndpoint X 0)
      (sphereCotensorArrowCone_base_zero hQ') k
    let hx := projection_cotensorEvaluation_eq_limitConeApex (Q' ≫ arrowEndpoint X 1)
      (sphereCotensorArrowCone_base_one hQ') k
    let π_K := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πK₁')) ≫ homMk πK₂'
    let π_x := eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πx₁')) ≫ homMk πx₂'
    inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' =
        𝟙 _ ↔
      eqToHom (congrArg HomotopyCategory.mk hK) ≫
        homMk (sphereCotensorApexEdge Q') ≫
        eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫
        J_x.map (homMk τ_x ≫ bx'.iso.hom) ≫ π_x =
      J_K.map (homMk τ_K ≫ bK'.iso.hom) ≫ π_K := by
  intro j_K j_x J_K J_x τ_K τ_x k hK hx π_K π_x
  have ht := bK'.piData.isLocalizationMorphism_transportedTruncation
    (sphereCotensorArrowCone_base_zero hQ') hlim₀'
  have hA := (mem_fullSubcategory_obj_zero _ _).1 A.property
  have hI : Function.Injective (fun w : J_K.obj (HomotopyCategory.mk bK'.piData.t) ⟶
      HomotopyCategory.mk A.val ↦ J_K.map (homMk τ_K) ≫ w) :=
    injective_comp_projected_zeroTruncation hX hA τ_K ht
  have ht_x := bx'.piData.isTruncatedObject
  have hComp := sphereHomotopyGroupTotalMap_comp_τ hX hQ' k τ_K τ_x ht ht_x
  change J_K.map (homMk τ_K) ≫
      canonicalSphereHomotopyGroupTotalMap hX bK'.piData bx'.piData hQ' hlim₀' hlim₁' =
    eqToHom (congrArg HomotopyCategory.mk hK) ≫ homMk (sphereCotensorApexEdge Q') ≫
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ J_x.map (homMk τ_x) at hComp
  refine (inducedSliceEndOfBanding_eq_id_iff_coefficient_projection hX hKconn A hqK' hlimK' hK₁' hK₂'
    hqx' hlimx' hx₁' hx₂' bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁').trans ?_
  change _ ≫ J_x.map bx'.iso.hom ≫ π_x = J_K.map bK'.iso.hom ≫ π_K ↔ _
  refine hI.eq_iff.symm.trans ?_
  rw [← Category.assoc (J_K.map (homMk τ_K)), hComp]
  simp only [J_K.map_comp, J_x.map_comp, Category.assoc]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Changing the spherical limit cone conjugates the projected truncation by the
comparison of the limit apices. -/
private theorem map_sphereTransportedTruncation {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ} {x : X _⦋0⦌}
    (D : SphereHomotopyGroupData hX m x)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q) :
    let F := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let k := boundaryLastVertex (m + 1)
    let h₀ := projection_cotensorEvaluation_eq_limitConeApex q hq k
    let h₁ := projection_cotensorEvaluation_eq_limitConeApex D.q D.hq k
    F.map (homMk (D.transportedTruncation hq hlim)) =
      eqToHom (congrArg HomotopyCategory.mk h₀) ≫
        (limitConeApexIso hq hlim D.hq D.hlim).hom ≫
        eqToHom (congrArg HomotopyCategory.mk h₁.symm) ≫
        F.map (homMk D.τ) := by
  intro F k h₀ h₁
  let θ := (cotensorComparisonIso hq hlim D.hq D.hlim k).hom
  have hθ := cotensorComparisonIso_projection hq hlim D.hq D.hlim k
  change eqToHom (congrArg HomotopyCategory.mk h₀.symm) ≫ F.map θ ≫
    eqToHom (congrArg HomotopyCategory.mk h₁) = _ at hθ
  have h := congrArg (fun z ↦
    eqToHom (congrArg HomotopyCategory.mk h₀) ≫ z ≫
      eqToHom (congrArg HomotopyCategory.mk h₁.symm)) hθ
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id] at h
  calc
    _ = F.map (θ ≫ homMk D.τ) :=
      congrArg F.map (D.homMk_transportedTruncation hq hlim)
    _ = F.map θ ≫ F.map (homMk D.τ) := F.map_comp _ _
    _ = _ := by
      rw [h]
      simp only [Category.assoc]

end HigherToposTheory.RelativeBandFunctor
