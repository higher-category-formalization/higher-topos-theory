module

public import HigherToposTheory.Chapter6.FilteredCompactRetract
public import HigherToposTheory.Chapter6.PullbackStableArrowClasses
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianConeLift
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FilteredPullbackLeg
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.ColimitTransformations

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

public section

namespace HigherToposTheory.RelativeCompactCartesianPushout

noncomputable section

local notation "I" => Δ[1]

private theorem coneLeg_point_eq :
    coneLeg (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
      (simplicialJoinStdIso 0 0).inv := by
  change (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const _ ×ₘ 𝟙 (Δ[0] : SSet.{u})) = _
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  have : (𝟙 (Δ[0] : SSet.{u}) ×ₘ 𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ := rfl
  rw [this, CategoryTheory.Functor.map_id, Category.comp_id]

private theorem bottomRight_corner' {X : SSet.{u}} (P : I ⊗ I ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ ≫ P) =
      stdSimplex.δ (0 : Fin 2) ≫ (leftCylinderEndpoint 1 I ≫ P) := by
  simp only [← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [leftCylinderEndpoint, SSet.ι₁, stdSimplex.δ_zero_eq_const]

/-- **Pulling a Cartesian cone back along a test square.** Let `β` be a Cartesian
transformation on a right cone with apex arrow `f`, and let `O` be a square with right edge
`f` and bottom edge `z : Z → Y`. There is a Cartesian transformation `βZ` on the same cone
whose base arrows are pullbacks of those of `β`, whose target diagram is the source of a
Cartesian transformation `γ` over the target diagram of `β`, and whose apex arrow is the left
edge of a pullback square `R` with the same right and bottom edges as `O`. -/
theorem exists_cartesianTestPullback {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (β : simplicialRightCone K ⟶ (ihom I).obj X) (hβ : IsCartesianTransformation β)
    (O : I ⊗ I ⟶ X)
    (hO : leftCylinderEndpoint 1 I ≫ O =
      arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β))) :
    ∃ (βZ γ : simplicialRightCone K ⟶ (ihom I).obj X) (R : I ⊗ I ⟶ X),
      IsCartesianTransformation βZ ∧ IsCartesianTransformation γ ∧
      γ ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 ∧
      βZ ≫ arrowEndpoint X 1 = γ ≫ arrowEndpoint X 0 ∧
      (∀ C : Set (I ⟶ X), IsPullbackStableArrowClass C → ∀ a : (simplicialRightCone K) _⦋0⦌,
        arrowVertexEquiv X (β.app (op ⦋0⦌) a) ∈ C →
        arrowVertexEquiv X (βZ.app (op ⦋0⦌) a) ∈ C) ∧
      IsPullbackSquare R ∧ leftCylinderEndpoint 1 I ≫ R = leftCylinderEndpoint 1 I ≫ O ∧
      SSet.ι₁ ≫ R = SSet.ι₁ ≫ O ∧
      leftCylinderEndpoint 0 I ≫ R =
        arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ βZ)) := by
  let A := simplicialRightCone K
  let z : I ⟶ X := SSet.ι₁ ≫ O
  let zp : (Δ[0] : SSet.{u}) ⟶ (ihom I).obj X :=
    SSet.yonedaEquiv.symm ((arrowVertexEquiv X).symm z)
  have hzp : zp ≫ arrowEndpoint X 1 = simplicialJoinInr K Δ[0] ≫ β ≫ arrowEndpoint X 1 := by
    rw [arrowEndpoint_of_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      edgeEndpointPoint_one]
    change _ = (simplicialRightConePoint.app K ≫ β) ≫ arrowEndpoint X 1
    rw [arrowEndpoint_of_point, edgeEndpointPoint_one, ← hO]
    exact bottomRight_corner' O
  obtain ⟨γ, hγ, hγt, hγa⟩ : ∃ γ : A ⟶ (ihom I).obj X, IsCartesianTransformation γ ∧
      γ ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 ∧
      simplicialRightConePoint.app K ≫ γ = zp :=
    exists_isCartesianTransformation_of_apex hp (β ≫ arrowEndpoint X 1) zp hzp
  let e : simplicialRightCone (Δ[0] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) := simplicialJoinStdIso.{u} 0 0
  have hpt : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫ e.hom = stdSimplex.δ (0 : Fin 2) := by
    have h := rightConeLeg_finish (J := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    rw [coneLeg_point_eq] at h
    exact ((Iso.comp_inv_eq _).1 h).symm
  let v₀ : (simplicialRightCone (Δ[0] : SSet.{u})) _⦋0⦌ :=
    (simplicialRightConeDiagram.app (Δ[0] : SSet.{u})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have hv₀ : (SSet.const v₀ : (Δ[0] : SSet.{u}) ⟶ _) ≫ e.hom = stdSimplex.δ (1 : Fin 2) := by
    have h := rightConeLeg_start (J := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm 0)
    rw [coneLeg_point_eq, SSet.const_comp] at h
    exact ((Iso.comp_inv_eq _).1 h).symm
  have hγ1 : γ ≫ arrowEndpoint X 1 = leftCylinderEndpoint 1 A ≫ uncurry γ := by
    rw [← curry_arrowEndpoint, curry_uncurry]
  have hγ0 : γ ≫ arrowEndpoint X 0 = leftCylinderEndpoint 0 A ≫ uncurry γ := by
    rw [← curry_arrowEndpoint, curry_uncurry]
  let G : A ⊗ simplicialRightCone (Δ[0] : SSet.{u}) ⟶ X :=
    (A ◁ e.hom) ≫ (β_ A I).hom ≫ uncurry γ
  let D : simplicialRightCone (Δ[0] : SSet.{u}) ⟶ (ihom A).obj X := curry G
  have htip : simplicialRightConePoint.app (Δ[0] : SSet.{u}) ≫ D =
      functionSpaceDiagramPoint (β ≫ arrowEndpoint X 1) := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurryPoint, ← hγt, hγ1]
    dsimp only [G]
    rw [← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hpt]
    have h : (A ◁ stdSimplex.δ (0 : Fin 2)) ≫ (β_ A I).hom =
        fst A (Δ[0] : SSet.{u}) ≫ leftCylinderEndpoint 1 A := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [h, Category.assoc]
  obtain ⟨θ, hθ, hθt, hθa⟩ := exists_cartesianConeLift hp D β hβ htip
  have hθG : θ ≫ arrowEndpoint X 1 = G := by rw [hθt, uncurry_curry]
  let βZ : A ⟶ (ihom I).obj X := atParameter v₀ ≫ θ
  let aK : A _⦋0⦌ := SSet.yonedaEquiv (simplicialRightConePoint.app K)
  let c₀ : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let l : I ⟶ (ihom I).obj X := coneLeg c₀ ≫ atDiagramPoint aK ≫ θ
  have hpK : simplicialRightConePoint.app K = SSet.const aK :=
    (Equiv.symm_apply_apply _ _).symm.trans (SSet.yonedaEquiv_symm_zero aK)
  refine ⟨βZ, γ, squareOfArrowEdge l, restrict_cartesianTransformation hθ v₀, hγ, hγt, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · -- target of `βZ`
    rw [Category.assoc, hθG, hγ0]
    dsimp only [G]
    rw [← Category.assoc, ← Category.assoc]
    congr 1
    have hv₀' : e.hom.app (op ⦋0⦌) v₀ = stdSimplex.obj₀Equiv.symm 0 := by
      have h := congrArg SSet.yonedaEquiv hv₀
      rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const] at h
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [leftCylinderEndpoint, SSet.const_comp, hv₀']
  · intro C hC b hk
    have hlim := hθ (coneLeg c₀ ≫ atDiagramPoint b)
    rw [Category.assoc] at hlim
    have h0 : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ coneLeg c₀ ≫ atDiagramPoint b ≫ θ) =
        β.app (op ⦋0⦌) b := by
      rw [← Category.assoc, rightConeLeg_finish, diagramPoint_apex θ β hθa, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ coneLeg c₀ ≫ atDiagramPoint b ≫ θ) =
        βZ.app (op ⦋0⦌) b := by
      rw [← Category.assoc, rightConeLeg_start, Category.assoc, SSet.yonedaEquiv_comp,
        SSet.yonedaEquiv_const]
      exact (diagramPoint_atParameter θ b v₀).symm
    have := hC _ hlim (h0 ▸ hk)
    rwa [h1] at this
  · have h := isPullbackSquare_squareOfArrowEdge hθ (coneLeg c₀ ≫ atDiagramPoint aK)
    simpa only [Category.assoc] using h
  · rw [squareOfArrowEdge_rightConeLeg_right, hO, diagramPoint_apex θ β hθa, hpK]
  · rw [squareOfArrowEdge_bottom]
    dsimp only [l]
    rw [Category.assoc, Category.assoc, hθG]
    dsimp only [G]
    have hA : atDiagramPoint aK ≫ (A ◁ e.hom) = e.hom ≫ atDiagramPoint aK := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    have hL : (atDiagramPoint aK : I ⟶ A ⊗ I) ≫ (β_ A I).hom =
        lift (𝟙 I) (stdSimplex.isTerminalObj₀.from I) ≫ (I ◁ simplicialRightConePoint.app K) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
        exact (CartesianMonoidalCategory.lift_fst _ _).symm
      · simp [hpK, SSet.comp_const]
    rw [← Category.assoc (atDiagramPoint aK), hA, coneLeg_point_eq]
    change e.inv ≫ e.hom ≫ (atDiagramPoint aK ≫ (β_ A I).hom) ≫ uncurry γ = _
    rw [Iso.inv_hom_id_assoc, hL, Category.assoc, ← uncurry_natural_left, hγa]
    dsimp only [zp]
    rw [SSet.yonedaEquiv_symm_zero, uncurry_arrowVertexEquiv_symm, ← Category.assoc, lift_fst,
      Category.id_comp]
  · rw [squareOfArrowEdge_rightConeLeg_left]
    apply congrArg (arrowVertexEquiv X)
    rw [SSet.yonedaEquiv_comp]
    exact (diagramPoint_atParameter θ aK v₀).symm


/-- **Compact apex source of a filtered Cartesian cone.** Let `β` be a Cartesian transformation
over a small `τ`-filtered colimit diagram of targets. If the apex target is `τ`-compact and every
base source is `τ`-compact, then the apex source is `τ`-compact. -/
theorem isKappaCompactObject_apexSource_of_cartesianColimitCone
    {J X : SSet.{u}} [X.Quasicategory] [FunctorToTypes.Small.{w} J] {τ : Cardinal.{v}}
    (hJ : IsKappaFiltered J τ) (β : simplicialRightCone J ⟶ (ihom I).obj X)
    (hβ : IsCartesianTransformation β) (hc : IsColimitDiagram (β ≫ arrowEndpoint X 1))
    (hT : IsKappaCompactObject.{u,v,w} τ ((β ≫ arrowEndpoint X 1).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app J))))
    (hk : ∀ k, IsKappaCompactObject.{u,v,w} τ
      ((simplicialRightConeDiagram.app J ≫ β ≫ arrowEndpoint X 0).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u,v,w} τ ((β ≫ arrowEndpoint X 0).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialRightConePoint.app J))) := by
  let f := arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ β))
  have tip : stdSimplex.δ (0 : Fin 2) ≫ f =
      simplicialRightConePoint.app J ≫ β ≫ arrowEndpoint X 1 := by
    rw [← edgeEndpointPoint_one, ← arrowEndpoint_of_point, Category.assoc]
  let R (k : J _⦋0⦌) := squareOfArrowEdge (coneLeg k ≫ β)
  have hf : f = arrowAt β (SSet.yonedaEquiv (simplicialRightConePoint.app J)) := by
    dsimp only [f]; rw [SSet.yonedaEquiv_comp]
  have h := isKappaCompactObject_source_of_filteredConePullbacks.{u,v,w} hJ
    (β ≫ arrowEndpoint X 1) hc f tip R
    (fun k ↦ isPullbackSquare_squareOfArrowEdge hβ _) (squareOfArrowEdge_rightConeLeg_right β)
    (fun k ↦ by
      dsimp only [R]
      rw [squareOfArrowEdge_bottom, Category.assoc]
      rfl)
    (by rw [SSet.yonedaEquiv_comp]; exact hT)
    (fun k ↦ by
      dsimp only [R]
      rw [← (corner_eq_row _ 0).1, (corner_eq_column _ 0).1, squareOfArrowEdge_rightConeLeg_left,
        arrowAt_endpoint]
      exact hk k)
  rw [hf, arrowAt_endpoint] at h
  exact h

/-- **Relative compactness from compact test pullbacks.** Let `β` be a Cartesian transformation
on a right cone. Suppose that for every Cartesian transformation `βZ` on the same cone obtained
by pulling `β` back along a test map (its arrows are pullbacks of those of `β`, and its target
diagram is the source of a Cartesian transformation over the target diagram of `β`), the source
of the apex arrow of `βZ` is `τ`-compact as soon as its target is. Then the apex arrow of `β` is
relatively `τ`-compact. -/
theorem isRelativelyKappaCompact_apex_of_testPullbacks {K X : SSet.{u}} [X.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint X 1))
    (β : simplicialRightCone K ⟶ (ihom I).obj X) (hβ : IsCartesianTransformation β)
    {τ : Cardinal.{v}}
    (h : ∀ βZ γ : simplicialRightCone K ⟶ (ihom I).obj X,
      IsCartesianTransformation βZ → IsCartesianTransformation γ →
      γ ≫ arrowEndpoint X 1 = β ≫ arrowEndpoint X 1 →
      βZ ≫ arrowEndpoint X 1 = γ ≫ arrowEndpoint X 0 →
      (∀ C : Set (I ⟶ X), IsPullbackStableArrowClass C → ∀ a : (simplicialRightCone K) _⦋0⦌,
        arrowVertexEquiv X (β.app (op ⦋0⦌) a) ∈ C →
        arrowVertexEquiv X (βZ.app (op ⦋0⦌) a) ∈ C) →
      IsKappaCompactObject.{u,v,w} τ ((βZ ≫ arrowEndpoint X 1).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialRightConePoint.app K))) →
      IsKappaCompactObject.{u,v,w} τ ((βZ ≫ arrowEndpoint X 0).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialRightConePoint.app K)))) :
    IsRelativelyKappaCompact.{u,v,w} τ
      (arrowVertexEquiv X (β.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)))) := by
  intro O hO hOPull hZ
  let aK := SSet.yonedaEquiv (simplicialRightConePoint.app K)
  have hO' : leftCylinderEndpoint 1 I ≫ O =
      arrowVertexEquiv X (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β)) := by
    rw [hO, SSet.yonedaEquiv_comp]
  obtain ⟨βZ, γ, R, hβZ, hγ, hγt, hβZt, hC, hR, hCol, hBot, hLeft⟩ :=
    exists_cartesianTestPullback hp β hβ O hO'
  have hLeft' : leftCylinderEndpoint 0 I ≫ R = arrowAt βZ aK := by
    rw [hLeft, SSet.yonedaEquiv_comp]
  have hc00 := corner_eq_row R 0
  have hc0 := (corner_eq_column R 0).1
  have hc1 := (corner_eq_column R 1).1
  simp only [hLeft', arrowAt_endpoint] at hc0 hc1
  have hTgt : IsKappaCompactObject.{u,v,w} τ ((βZ ≫ arrowEndpoint X 1).app (op ⦋0⦌) aK) := by
    rw [← hc1, hc00.2, hBot]
    exact hZ
  have hSrc := h βZ γ hβZ hγ hγt hβZt hC hTgt
  rw [← hc0, hc00.1] at hSrc
  exact isKappaCompactObject_corner_of_pullbackSquares O R hOPull hR hCol.symm hBot.symm hSrc

end
end HigherToposTheory.RelativeCompactCartesianPushout

end
