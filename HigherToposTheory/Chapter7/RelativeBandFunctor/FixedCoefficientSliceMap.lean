module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.FixedCoefficientTruncation
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeMarkings
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ApexCoefficientMap

/-! # Transport of a given band in the slice

The sphere cone of an actual gerbe map determines an endomorphism of its
fixed discrete coefficient. The construction and the identity test apply
in every positive degree.
-/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

section

variable {C : SSet.{u + 1}} [C.Quasicategory] [CartesianMonoidalCategory C.HomotopyCategory]
  {hC : IsInfinityTopos.{u, u + 1} C} {m : ℕ} {y : C _⦋0⦌}
  {A : (truncatedObjects 0 C : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
  {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ C}
  (hq : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const y) (SSet.const A.val))
  (hl : IsLimitDiagram q)
  {p₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) y}
  {p₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)) A.val}
  (h₁ : SSet.yonedaEquiv.symm p₁.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q)
  (h₂ : SSet.yonedaEquiv.symm p₂.edge = (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q)
  (bnd : GerbeBanding hC m y A hq hl h₁ h₂)

/-- The coefficient map of a banding on any chosen sphere limit cone. -/
public def bandingApexCoefficientMap
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hl' : IsLimitDiagram q') :
    HomotopyCategory.mk (limitConeApex q') ⟶ HomotopyCategory.mk A.val :=
  let J := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C))
  let β := J.map bnd.iso.hom ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex p₁)) ≫ homMk p₂
  apexCoefficientMap bnd.piData β hq' hl'

/-- The total sphere apex is the vertex of the banding's chosen limit cone. -/
public theorem bandingTotalSphereApex_eq :
    bandingTotalSphereApex (bnd := bnd) = limitConeApex bnd.piData.q :=
  projection_cotensorEvaluation_eq_limitConeApex bnd.piData.q bnd.piData.hq
    (boundaryLastVertex (m + 1))

set_option backward.isDefEq.respectTransparency false in
/-- Changing the sphere cone transports the projected truncation by the apex isomorphism. -/
public theorem bandingApexCoefficientMap_eq
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hl' : IsLimitDiagram q') :
    let e := (limitConeApexIso hq' hl' bnd.piData.hq bnd.piData.hlim) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (bandingTotalSphereApex_eq hq hl h₁ h₂ bnd).symm)
    bandingApexCoefficientMap hq hl h₁ h₂ bnd hq' hl' =
      e.hom ≫ homMk (bandingProjectedTruncation (bnd := bnd)) := by
  intro e
  rw [homMk_bandingProjectedTruncation]
  dsimp only [bandingApexCoefficientMap, apexCoefficientMap, e, Iso.trans_hom, eqToIso.hom]
  rw [Functor.map_comp]
  simp only [Category.assoc]

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The apex coefficient map of a supplied banding has the universal property
of discrete truncation on every choice of sphere cone. -/
public theorem bijective_precomp_bandingApexCoefficientMap
    (hy : IsNConnectiveObject ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) y)
    (r : C ⟶ sliceAt C y)
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection
      (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) r)
    (adj : SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C)) ⊣
      SSet.mapHomotopyCategory r)
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ C}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y) (hl' : IsLimitDiagram q')
    {B : C _⦋0⦌} (hB : IsTruncatedObject 0 B) :
    Function.Bijective (fun v : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk B ↦
      bandingApexCoefficientMap hq hl h₁ h₂ bnd hq' hl' ≫ v) := by
  let e := (limitConeApexIso hq' hl' bnd.piData.hq bnd.piData.hlim) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (bandingTotalSphereApex_eq hq hl h₁ h₂ bnd).symm)
  let ρ := bandingProjectedTruncation (bnd := bnd)
  have hρ := isLocalizationMorphism_bandingProjectedTruncation hq hl h₁ h₂ bnd hy r hrAdj adj
  have hBij := ((isLocalizationMorphism_zero_iff_bijective ρ).1 hρ).2 B hB
  have hApex := bandingApexCoefficientMap_eq hq hl h₁ h₂ bnd hq' hl'
  have hEq : (fun v : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk B ↦
      bandingApexCoefficientMap hq hl h₁ h₂ bnd hq' hl' ≫ v) =
      (fun z ↦ e.hom ≫ z) ∘ (fun v ↦ homMk ρ ≫ v) := by
    funext v
    rw [hApex, Category.assoc]
    rfl
  rw [hEq]
  exact e.symm.homFromEquiv.bijective.comp hBij

end

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The fixed coefficient endomorphism is the unique map through the
actual source sphere truncation. Its identity condition is the induced
fixed-band identity, including in degree one. -/
public theorem existsUnique_fixedBandSliceEnd {X : SSet.{u + 1}}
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
    (hlim₁' : IsLimitDiagram (Q' ≫ arrowEndpoint X 1))
    (r : X ⟶ sliceAt X K')
    (hrAdj : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection
      (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X)) r)
    (adj : SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const K' : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⊣
      SSet.mapHomotopyCategory r) :
    let a₀ := bandingApexCoefficientMap hqK' hlimK' hK₁' hK₂' bK'
      (sphereCotensorArrowCone_base_zero hQ') hlim₀'
    let a₁ := bandingApexCoefficientMap hqx' hlimx' hx₁' hx₂' bx'
      (sphereCotensorArrowCone_base_one hQ') hlim₁'
    ∃! η : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk A.val,
      (a₀ ≫ η = homMk (sphereCotensorApexEdge Q') ≫ a₁) ∧
      (η = 𝟙 _ ↔
        inducedSliceEndOfBanding hX A hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' = 𝟙 _) := by
  intro a₀ a₁
  have hA : IsTruncatedObject 0 A.val := (mem_fullSubcategory_obj_zero _ _).1 A.property
  let hq₀ := sphereCotensorArrowCone_base_zero hQ'
  let w := homMk (sphereCotensorApexEdge Q')
  have hBij : Function.Bijective
      (fun v : HomotopyCategory.mk A.val ⟶ HomotopyCategory.mk A.val ↦ a₀ ≫ v) :=
    bijective_precomp_bandingApexCoefficientMap hqK' hlimK' hK₁' hK₂' bK' hKconn r hrAdj adj hq₀ hlim₀' hA
  obtain ⟨η, hη⟩ := hBij.2 (w ≫ a₁)
  have hId := inducedSliceEndOfBanding_eq_id_iff_apexCoefficientMap hX hKconn A
    hqK' hlimK' hK₁' hK₂' hqx' hlimx' hx₁' hx₂' bK' bx' f' he' P' hQ' hlim' hlim₀' hlim₁'
  refine ⟨η, ⟨hη, ?_⟩, ?_⟩
  · refine Iff.trans ?_ hId.symm
    change η = 𝟙 _ ↔ w ≫ a₁ = a₀
    rw [← hη]
    exact (hBij.1.eq_iff' (Category.comp_id a₀)).symm
  · intro ζ hζ
    exact hBij.1 (hζ.1.trans hη.symm)

end

end HigherToposTheory.RelativeBandFunctor
