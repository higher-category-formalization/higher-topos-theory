module

public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter4.Cofinality
public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import LeanFormalizations.Quasicategories.FixedSourceArrows

import all HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter5.IndNCategories
import HigherToposTheory.Chapter5.KappaCofinalImpliesCofinal
import HigherToposTheory.Chapter5.KappaCofinalUndercategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
import HigherToposTheory.Chapter6.SliceCounitSquares
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.PointUndercategoryYoneda
import LeanFormalizations.Quasicategories.RightConeAnodyne

/-!
# Lifting maps out of compact objects to filtered colimit cones

Let `c : K▹ ⟶ X` be a `κ`-filtered colimit cone with apex `y`, let `x` be a `κ`-compact object of
`X`, and let `g : x ⟶ y`. In an ordinary category `g` factors through some `c k`, and then
compatibly through all objects of the diagram under `k`. This file proves the ∞-categorical form of
this statement, as a lift along the projection `X_{x/} ⟶ X`:

* `IsKappaCompactObject.exists_fixedSourceArrows_lift`: there are a small `κ`-filtered `J`, a
  cofinal map `h : J ⟶ K` and a family of arrows `Φ : J▹ ⟶ {x} ×_X X^{Δ¹}` over `c ∘ h▹`, whose
  value at the cone point is `g`, up to homotopy.

Compactness gives a factorization of `g` through one object `c k`. Then `J` is the undercategory
`K_{k/}`, and the factorizations are the composites of `x ⟶ c k` with the values of `c`: this
family exists since `K_{k/}▹` has the initial object `id_k`.

The result replaces, for maps out of one object, the description of diagrams of `κ`-filtered
colimits as `κ`-filtered colimits of diagrams in the proof of [HTT Proposition
5.4.4.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=452).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open MonoidalClosed (uncurry curry)
open LeanFormalizations.Quasicategories (arrowEndpoint fixedSourceArrows fixedSourceArrowsInclusion
  fixedSourceArrowsTarget leftFibrations_fixedSourceArrowsTarget pointUndercategoryIdentity
  isInitial_pointUndercategoryIdentity leftAnodyneExtensions
  leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex leftFibrations
  leftAnodyneExtensions_le_anodyneExtensions pointUndercategoryIdentity_comp_projection)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem small_simplicialUndercategory_const {K : SSet.{u}} [FunctorToTypes.Small.{w} K]
    (k : K _⦋0⦌) : FunctorToTypes.Small.{w}
      (simplicialUndercategory (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)) := by
  intro d
  induction d using Opposite.rec with | op d =>
  obtain ⟨n⟩ := d
  have : Small.{w} (simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶ K) :=
    small_of_injective ((((simplicialJoinStdIso 0 n).homCongr (Iso.refl K)).trans
      SSet.yonedaEquiv).injective)
  exact small_of_injective (β := (simplicialJoin (Δ[0] : SSet.{u}) (Δ[n] : SSet.{u}) ⟶ K))
    (f := fun f ↦ f.right) fun f g h ↦ Under.UnderMorphism.ext h

theorem arrowVertexEdge_functionSpaceVertex {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (arrowVertexEdge (functionSpaceVertexEquiv _ X f)).edge = SSet.yonedaEquiv f := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have h' : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ X f)) =
      fst (Δ[1] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f := by
    simpa only [h, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint f Δ[0]
  change SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
    uncurry _) = _
  rw [h', lift_fst_assoc, Category.id_comp]

theorem constMap_app_vertex {L X : SSet.{u}} (x : X _⦋0⦌) (l : L _⦋0⦌) :
    (SSet.const x : L ⟶ X).app (op ⦋0⦌) l = x := by
  have h := congrArg SSet.yonedaEquiv (SSet.const_comp (X := (Δ[0] : SSet.{u})) l
    (SSet.const x : L ⟶ X))
  rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
  exact h.symm

/-- The arrows with fixed source `x` have source `x`. -/
theorem fixedSourceArrowsInclusion_comp_arrowEndpoint {X : SSet.{u}} (x : X _⦋0⦌) :
    fixedSourceArrowsInclusion x ≫ arrowEndpoint X 0 = SSet.const x :=
  pullback.condition.trans (SSet.comp_const _ _)

/-- Arrows with a fixed source extend along a left anodyne point. -/
private theorem exists_arrowFamily_of_leftAnodyne {L X : SSet.{u}} [X.Quasicategory] {l : L _⦋0⦌}
    (hl : leftAnodyneExtensions (SSet.const l : (Δ[0] : SSet.{u}) ⟶ L)) (q : L ⟶ X) {x : X _⦋0⦌}
    (a : X.Edge x (q.app (op ⦋0⦌) l)) :
    ∃ Φ : L ⟶ fixedSourceArrows x, Φ ≫ fixedSourceArrowsTarget x = q ∧
      a.edge = (arrowVertexEdge ((Φ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) l)).edge := by
  let α : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌ :=
    functionSpaceVertexEquiv _ X (SSet.yonedaEquiv.symm a.edge)
  have hα (i : Fin 2) : (arrowEndpoint X i).app (op ⦋0⦌) α =
      (SSet.yonedaEquiv.symm a.edge : (Δ[1] : SSet.{u}) ⟶ X).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm i) :=
    evalAtVertex_app_functionSpaceVertexEquiv _ _
  have h₀ : (arrowEndpoint X 0).app (op ⦋0⦌) α = x := by
    have h := a.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact (hα 0).trans h'
  have h₁ : (arrowEndpoint X 1).app (op ⦋0⦌) α = q.app (op ⦋0⦌) l := by
    have h := a.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    exact (hα 1).trans h'
  let t : (Δ[0] : SSet.{u}) ⟶ fixedSourceArrows x := pullback.lift (SSet.const α) (𝟙 _) (by
    rw [SSet.const_comp, h₀, Category.id_comp])
  have ht : t ≫ fixedSourceArrowsInclusion x = SSet.const α := pullback.lift_fst _ _ _
  have := hl _ (leftFibrations_fixedSourceArrowsTarget x)
  have sq : CommSq t (SSet.const l) (fixedSourceArrowsTarget x) q := ⟨by
    rw [fixedSourceArrowsTarget, ← Category.assoc, ht, SSet.const_comp, SSet.const_comp, h₁]⟩
  refine ⟨sq.lift, sq.fac_right, ?_⟩
  have h : (sq.lift ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) l = α := by
    have h := congrArg (· ≫ fixedSourceArrowsInclusion x) sq.fac_left
    rw [Category.assoc, ht, SSet.const_comp] at h
    have h' := congrArg SSet.yonedaEquiv h
    rwa [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
  rw [h, arrowVertexEdge_functionSpaceVertex, Equiv.apply_symm_apply]

private theorem yonedaEquiv_symm_id_edge {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm (Edge.id x).edge = SSet.const (X := (Δ[1] : SSet.{u})) x := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]

/-- The ends of the leg of a cone at a vertex. -/
private theorem δ_one_simplicialJoinStdIso_inv : stdSimplex.δ (1 : Fin 2) ≫
    (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInl _ _ := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) = _
  congr 1; ext i; fin_cases i; rfl

private theorem δ_zero_simplicialJoinStdIso_inv : stdSimplex.δ (0 : Fin 2) ≫
    (simplicialJoinStdIso.{u} 0 0).inv = simplicialJoinInr _ _ := by
  rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
  congr 1; ext i; fin_cases i; rfl

private def rightConeLegMap {J : SSet.{u}} (j : J _⦋0⦌) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ simplicialJoin J Δ[0] :=
  simplicialRightConeFunctor.map (SSet.const j)

/-- The leg of the cone `J▹` at a vertex of `J`. -/
def simplicialRightConeLeg {J : SSet.{u}} (j : J _⦋0⦌) :
    (simplicialRightCone J).Edge ((simplicialJoinInl J Δ[0]).app (op ⦋0⦌) j)
      (simplicialRightConeVertex J) :=
  Edge.mk (X := simplicialJoin J Δ[0])
    (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫ rightConeLegMap j))
    (by
      have h : simplicialJoinInl _ _ ≫ rightConeLegMap j =
          SSet.const j ≫ simplicialJoinInl J Δ[0] :=
        simplicialJoinInl_naturality _ _
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_one_simplicialJoinStdIso_inv, h,
        SSet.const_comp, SSet.yonedaEquiv_const])
    (by
      have h : simplicialJoinInr _ _ ≫ rightConeLegMap j = simplicialJoinInr J Δ[0] :=
        (simplicialJoinInr_naturality _ _).trans (Category.id_comp _)
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, δ_zero_simplicialJoinStdIso_inv, h]
      rfl)

/-- A family of arrows with constant source is compatible with the edges of its base. -/
private theorem homMk_comp_of_constant_source {L X : SSet.{u}} {x p q : X _⦋0⦌}
    (H : L ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (hH : H ≫ arrowEndpoint X 0 = SSet.const x)
    {v w : L _⦋0⦌} (l : L.Edge v w) {a : X.Edge x p} {b : X.Edge x q} {e : X.Edge p q}
    (ha : a.edge = (arrowVertexEdge (H.app (op ⦋0⦌) v)).edge)
    (hb : b.edge = (arrowVertexEdge (H.app (op ⦋0⦌) w)).edge)
    (he : e.edge = (H ≫ arrowEndpoint X 1).app (op ⦋1⦌) l.edge) :
    homMk a ≫ homMk e = homMk b := by
  have h := (isSquareWithSides_uncurry_edge (l.map H)).of_edge_eq (xb' := Edge.id x) ha (by
    have h := congrArg (fun k : L ⟶ X ↦ k.app (op ⦋1⦌) l.edge) hH
    refine Eq.trans ?_ h.symm
    apply SSet.yonedaEquiv.symm.injective
    rw [yonedaEquiv_symm_id_edge, ← SSet.yonedaEquiv_symm_comp, SSet.comp_const]) he hb
  have h' := homMk_comp_eq_of_square h.left h.top h.bottom h.right
  rwa [HomotopyCategory.homMk_id, Category.id_comp] at h'

/-- **Maps out of compact objects lift to filtered colimit cones.** -/
theorem IsKappaCompactObject.exists_fixedSourceArrows_lift {X K : SSet.{u}} [X.Quasicategory]
    [FunctorToTypes.Small.{w} K] {κ : Cardinal.{v}} {x y : X _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (hy : simplicialRightConePoint.app K ≫ c = SSet.const y) (g : X.Edge x y) :
    ∃ (J : SSet.{u}) (_ : FunctorToTypes.Small.{w} J) (_ : IsKappaFiltered J κ) (h : J ⟶ K)
      (_ : IsCofinal h) (Φ : simplicialRightCone J ⟶ fixedSourceArrows x) (g' : X.Edge x y),
      Φ ≫ fixedSourceArrowsTarget x = simplicialRightConeFunctor.map h ≫ c ∧
        g'.edge = (arrowVertexEdge ((Φ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌)
          (simplicialRightConeVertex J))).edge ∧ homMk g' = homMk g := by
  have hKq : K.Quasicategory := hK.1
  obtain ⟨k, T, hT₀, hT₁⟩ := hx.exists_triangle_along_filteredConeLeg hK c hc hy g
  let p : (Δ[0] : SSet.{u}) ⟶ K := SSet.const k
  let J : SSet.{u} := simplicialUndercategory p
  let h : J ⟶ K := simplicialUndercategoryProjection p
  have hΔ : HasCardinalLT (Δ[0] : SSet.{u}).N κ := hasCardinalLT_of_finite _ _ hK.2.1.aleph0_le
  obtain ⟨hJ, hh⟩ := hK.undercategoryProjection_kappaCofinal hΔ p
  let i₀ : J _⦋0⦌ := pointUndercategoryIdentity k
  have hi : leftAnodyneExtensions (SSet.const i₀ : (Δ[0] : SSet.{u}) ⟶ J) :=
    (isInitial_pointUndercategoryIdentity k).leftAnodyneExtensions_point
  have hih : (SSet.const i₀ : (Δ[0] : SSet.{u}) ⟶ J) ≫ h = p :=
    (congrArg (_ ≫ ·) (simplicialUndercategoryIsoShared_projection p).symm).trans
      (pointUndercategoryIdentity_comp_projection k)
  let l : (simplicialRightCone J) _⦋0⦌ := (simplicialJoinInl J Δ[0]).app (op ⦋0⦌) i₀
  have hl : leftAnodyneExtensions (SSet.const l : (Δ[0] : SSet.{u}) ⟶ simplicialRightCone J) := by
    have h₁ := leftAnodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex (SSet.const i₀)
      (leftAnodyneExtensions_le_anodyneExtensions _ hi)
    have h₂ : leftAnodyneExtensions (SSet.const i₀ ≫ simplicialJoinInl J Δ[0]) :=
      leftFibrations.llp.comp_mem _ _ hi h₁
    rwa [SSet.const_comp] at h₂
  let q : simplicialJoin J Δ[0] ⟶ X := simplicialRightConeFunctor.map h ≫ c
  -- The leg of `J▹` at the initial vertex of `J`.
  have hq : rightConeLegMap i₀ ≫ q = simplicialRightConeFunctor.map p ≫ c :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c)
      ((simplicialRightConeFunctor.map_comp _ _).symm.trans
        (congrArg simplicialRightConeFunctor.map hih)))
  have hℓ : ((simplicialJoinStdIso 0 0).inv ≫ rightConeLegMap i₀) ≫ q = stdSimplex.δ 0 ≫ T := by
    rw [Category.assoc, hq]
    exact hT₀.symm
  have hℓ' : q.app (op ⦋1⦌) (simplicialRightConeLeg i₀).edge =
      SSet.yonedaEquiv (stdSimplex.δ 0 ≫ T) := by
    rw [← hℓ]
    exact (SSet.yonedaEquiv_comp _ q).symm
  have hqy : q.app (op ⦋0⦌) (simplicialRightConeVertex J) = y := by
    have h₁ : simplicialRightConePoint.app J ≫ q = SSet.const y := by
      rw [← hy]
      refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) ?_)
      exact (simplicialRightConePoint.naturality h).symm.trans (Category.id_comp _)
    have h₂ := congrArg SSet.yonedaEquiv h₁
    rw [SSet.yonedaEquiv_const] at h₂
    exact (SSet.yonedaEquiv_comp (simplicialJoinInr J Δ[0]) q).symm.trans h₂
  let e : X.Edge (q.app (op ⦋0⦌) l) y := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ T))
    (by rw [← hℓ']; exact ((simplicialRightConeLeg i₀).map q).src_eq)
    (by rw [← hℓ']; exact ((simplicialRightConeLeg i₀).map q).tgt_eq.trans hqy)
  let a : X.Edge x (q.app (op ⦋0⦌) l) := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ T))
    (by
      have h : (stdSimplex.δ 1 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 1 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, hT₁,
        g.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _)
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc,
        stdSimplex.yonedaEquiv_δ_comp]
      exact e.src_eq)
  have hage : homMk a ≫ homMk e = homMk g := HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk (SSet.yonedaEquiv T) (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      (stdSimplex.yonedaEquiv_δ_comp _ _).symm
      ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv hT₁).trans (Equiv.apply_symm_apply _ _))))
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_arrowFamily_of_leftAnodyne hl q a
  have hΦ₀ : (Φ ≫ fixedSourceArrowsInclusion x) ≫ arrowEndpoint X 0 = SSet.const x := by
    rw [Category.assoc, fixedSourceArrowsInclusion_comp_arrowEndpoint, SSet.comp_const]
  have hΦ₁ : (Φ ≫ fixedSourceArrowsInclusion x) ≫ arrowEndpoint X 1 = q :=
    (Category.assoc _ _ _).trans hΦ
  let g' : X.Edge x y := Edge.mk (arrowVertexEdge ((Φ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌)
      (simplicialRightConeVertex J))).edge
    ((arrowVertexEdge _).src_eq.trans ((congrArg (fun k : simplicialJoin J Δ[0] ⟶ X ↦
      k.app (op ⦋0⦌) (simplicialRightConeVertex J)) hΦ₀).trans (constMap_app_vertex x _)))
    (((arrowVertexEdge _).tgt_eq.trans
      (congrArg (fun k : simplicialJoin J Δ[0] ⟶ X ↦
        k.app (op ⦋0⦌) (simplicialRightConeVertex J)) hΦ₁)).trans hqy)
  refine ⟨J, small_simplicialUndercategory_const k, hJ, h,
    hh.isCofinal hK.2.1 hJ.isFiltered hK.isFiltered, Φ, g', hΦ, rfl, ?_⟩
  rw [← hage]
  exact (homMk_comp_of_constant_source _ hΦ₀ (simplicialRightConeLeg i₀) (e := e) hΦa rfl
    (hℓ'.symm.trans (congrArg (fun k : simplicialJoin J Δ[0] ⟶ X ↦
      k.app (op ⦋1⦌) (simplicialRightConeLeg i₀).edge) hΦ₁.symm))).symm

end

end HigherToposTheory
