module

public import HigherToposTheory.Chapter6.TopologicalLocalizationsPresentable

import HigherToposTheory.Chapter2.CartesianFibrations
import HigherToposTheory.Chapter5.AccessibleLocalizationGenerators
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter6.ClassifyingObjects
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.PresentableArrowPullbacks
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Unconditional accessibility of topological localizations of presentable quasicategories

This module completes the proof of
[HTT Corollary 6.2.1.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=595)
(April 9, 2017, printed p. 577) for every presentable quasicategory `X`
(`IsPresentableQuasicategory`), **without** assuming that small colimits in `X` are universal.

The printed proof of HTT Proposition 6.2.1.5 uses universal small colimits to propagate
small monomorphism generation from an arbitrary small generating set under all colimits.
For a presentable quasicategory `X`, however, HTT Theorem 5.5.1.1 provides a small regular
cardinal `κ` at which `X` is both `κ`-accessible (`IsKappaAccessibleQuasicategory X κ`) and
a reflective localization of small-space presheaves whose fully faithful right adjoint `G`
preserves small `κ`-filtered colimits. Since `G` also preserves pullbacks and small colimits
in presheaves are universal, every small `κ`-filtered shape `K` has universal colimits in `X`
(`IsPresentableQuasicategory.exists_kappa_accessible_and_hasUniversalFilteredColimits`).

Using `κ`-filtered universality alone:
* every subobject poset `Subobject X U` is small (by the sieve-signature argument on the
  `κ`-compact generators, using `κ`-filtered presentations instead of general colimits);
* every topological strongly saturated class `S` in `X` is generated as a strongly saturated
  class by a small subset of monomorphisms
  (`IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_isPresentableQuasicategory`);
* every topological localization `L : X ⟶ Y` of a presentable quasicategory `X` is both
  accessible and left exact
  (`IsPresentableQuasicategory.isAccessible_topologicalLocalization`,
  `IsPresentableQuasicategory.isAccessible_and_isLeftExact_topologicalLocalization`,
  `IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_topologicalLocalization`).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoint_postcomp exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.LocalEquivalences (IsStronglySaturated)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Private arrow-square and Cartesian-edge helpers -/

private theorem homMk_congr_edge_eq {C : SSet.{u}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (ha : a = a') (hb : b = b') :
    (eqToIso (congrArg HomotopyCategory.mk ha)).hom ≫ homMk e' =
      homMk e ≫ (eqToIso (congrArg HomotopyCategory.mk hb)).hom := by
  subst ha; subst hb
  rw [Edge.ext h]
  simp

private theorem isMonomorphism_congr_edge {C : SSet.{u}} [C.Quasicategory] {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge) :
    IsMonomorphism e ↔ IsMonomorphism e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans (h ▸ e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans (h ▸ e'.tgt_eq)
  obtain rfl : e = e' := Edge.ext h
  rfl

private theorem edgeOfArrowVertex_eq_arrowVertexEquiv {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    edgeOfArrowVertex v = arrowVertexEquiv X v :=
  rfl

private theorem arrowEndpoint_app_zero_arrowVertex_zero {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (arrowEndpoint X 0).app (op ⦋0⦌) (arrowVertex f) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f) := by
  have h := arrowVertexEdge_edge_eq (arrowVertex f)
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv, edgeOfArrowVertex_arrowVertex] at h
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← h]
  exact (arrowVertexEdge (arrowVertex f)).src_eq.symm

private theorem arrowEndpoint_app_zero_arrowVertex_one {X : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ X) :
    (arrowEndpoint X 1).app (op ⦋0⦌) (arrowVertex f) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  have h := arrowVertexEdge_edge_eq (arrowVertex f)
  rw [← edgeOfArrowVertex_eq_arrowVertexEquiv, edgeOfArrowVertex_arrowVertex] at h
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← h]
  exact (arrowVertexEdge (arrowVertex f)).tgt_eq.symm

private theorem arrowEndpoint_app_zero_eq_one {X : SSet.{u}}
    (v : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌) :
    (arrowEndpoint X 1).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeOfArrowVertex v) := by
  have h := arrowEndpoint_app_zero_arrowVertex_one (edgeOfArrowVertex v)
  rwa [arrowVertex_edgeOfArrowVertex] at h

private theorem arrowSquare_endpoint_src {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    X.δ 1 (SSet.yonedaEquiv (E ≫ arrowEndpoint X i)) =
      (arrowEndpoint X i).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex.δ_one_eq_const,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem arrowSquare_endpoint_tgt {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    X.δ 0 (SSet.yonedaEquiv (E ≫ arrowEndpoint X i)) =
      (arrowEndpoint X i).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex.δ_zero_eq_const,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]

private theorem arrowSquare_vert_edge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    SSet.yonedaEquiv.symm (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))).edge =
      lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ uncurry E := by
  rw [arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv, Equiv.symm_apply_apply]
  unfold edgeOfArrowVertex
  have hconst : SSet.yonedaEquiv.symm (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) ≫ E := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hconst, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]

private theorem arrowSquare_side_edge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i : Fin 2) :
    E ≫ arrowEndpoint X i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ uncurry E := by
  rw [← curry_uncurry E, LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry]
  rfl

private abbrev arrowSquareTopEdge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Edge ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  Edge.mk (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0))
    (arrowSquare_endpoint_src E 0) (arrowSquare_endpoint_tgt E 0)

private abbrev arrowSquareBotEdge {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    Edge ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  Edge.mk (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1))
    (arrowSquare_endpoint_src E 1) (arrowSquare_endpoint_tgt E 1)

private theorem arrowSquare_homMk_comm {X : SSet.{u}}
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X) :
    homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫
        homMk (arrowSquareBotEdge E) =
      homMk (arrowSquareTopEdge E) ≫
        homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
  homMk_comp_eq_of_square (arrowSquare_vert_edge E 0)
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 0])
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 1])
    (arrowSquare_vert_edge E 1)

private theorem arrowSquare_pullback_exists_hom {X : SSet.{u}} [X.Quasicategory]
    (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (hE : IsCartesianEdge (arrowEndpoint X 1) E)
    {w : X _⦋0⦌}
    (φ : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk
        ((arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
    (ψ : HomotopyCategory.mk w ⟶
      HomotopyCategory.mk
        ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))))
    (h : φ ≫ homMk (arrowSquareBotEdge E) =
      ψ ≫ homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) :
    ∃ χ : HomotopyCategory.mk w ⟶
        HomotopyCategory.mk
          ((arrowEndpoint X 0).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))),
      χ ≫ homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = φ ∧
      χ ≫ homMk (arrowSquareTopEdge E) = ψ :=
  ((isCartesianEdge_arrowTarget_iff_isPullbackSquare E).1 hE).exists_hom
    (arrowSquare_vert_edge E 0)
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 0)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 0])
    (by
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)) = _
      rw [Equiv.symm_apply_apply, arrowSquare_side_edge E 1])
    (arrowSquare_vert_edge E 1)
    φ ψ h

private def rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ simplicialJoin K (Δ[0] : SSet.{u}) :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u}))

private theorem δ_one_rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k =
      SSet.const k ≫ simplicialJoinInl K (Δ[0] : SSet.{u}) := by
  unfold rightConeRadialEdge
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [h1, simplicialJoinInl_naturality]

private theorem δ_zero_rightConeRadialEdge (K : SSet.{u}) (k : K _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k =
      simplicialJoinInr K (Δ[0] : SSet.{u}) := by
  unfold rightConeRadialEdge
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    apply (cancel_mono (simplicialJoinStdIso.{u} 0 0).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro j; fin_cases j; rfl
  rw [h0, simplicialJoinInr_naturality, Category.id_comp]

private theorem isCartesianEdge_comp_simplex {X : SSet.{u}} [X.Quasicategory]
    {F G : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X}
    (hF : IsCartesianEdge (arrowEndpoint X 1) F)
    (hG : IsCartesianEdge (arrowEndpoint X 1) G)
    (hmatch : stdSimplex.δ (0 : Fin 2) ≫ F = stdSimplex.δ (1 : Fin 2) ≫ G) :
    ∃ H : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      IsCartesianEdge (arrowEndpoint X 1) H ∧
      stdSimplex.δ (1 : Fin 2) ≫ H = stdSimplex.δ (1 : Fin 2) ≫ F ∧
      stdSimplex.δ (0 : Fin 2) ≫ H = stdSimplex.δ (0 : Fin 2) ≫ G := by
  let A := (ihom (Δ[1] : SSet.{u})).obj X
  let : A.Quasicategory := functorSimplicialSet_quasicategory _ _
  let eF : Edge (A.δ 1 (SSet.yonedaEquiv F)) (A.δ 0 (SSet.yonedaEquiv F)) :=
    Edge.mk' (SSet.yonedaEquiv F)
  have hmatch' : A.δ 0 (SSet.yonedaEquiv F) = A.δ 1 (SSet.yonedaEquiv G) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.stdSimplex.yonedaEquiv_δ_comp, hmatch]
  let eG : Edge (A.δ 0 (SSet.yonedaEquiv F)) (A.δ 0 (SSet.yonedaEquiv G)) :=
    Edge.mk (SSet.yonedaEquiv G) hmatch'.symm rfl
  let σ := SSet.Edge.compStruct eF eG
  let s : (Δ[2] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm σ.simplex
  have hs₂ : stdSimplex.δ (2 : Fin 3) ≫ s = F := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact σ.d₂
  have hs₀ : stdSimplex.δ (0 : Fin 3) ≫ s = G := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact σ.d₀
  let H : (Δ[1] : SSet.{u}) ⟶ A := stdSimplex.δ (1 : Fin 3) ≫ s
  have hH_cart : IsCartesianEdge (arrowEndpoint X 1) H := by
    let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    exact (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last
      (arrowEndpoint X 1) s (hs₀.symm ▸ hG)).1 (hs₂.symm ▸ hF)
  have hH_src : stdSimplex.δ (1 : Fin 2) ≫ H = stdSimplex.δ (1 : Fin 2) ≫ F := by
    rw [← hs₂, ← Category.assoc, ← Category.assoc]
    congr 1
    exact (CosimplicialObject.δ_comp_δ stdSimplex (i := 1) (j := 1) (le_refl 1)).symm
  have hH_tgt : stdSimplex.δ (0 : Fin 2) ≫ H = stdSimplex.δ (0 : Fin 2) ≫ G := by
    rw [← hs₀, ← Category.assoc, ← Category.assoc]
    congr 1
  exact ⟨H, hH_cart, hH_src, hH_tgt⟩

private theorem isColimitDiagram_arrow_of_endpoints {X K : SSet.{u}} [X.Quasicategory]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
    (h₀ : IsColimitDiagram (q ≫ arrowEndpoint X 0))
    (h₁ : IsColimitDiagram (q ≫ arrowEndpoint X 1)) :
    IsColimitDiagram q := by
  apply LocalEquivalences.colimit_of_arrowEndpoints
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

/-! ### Section 1: Pullbacks commute with small `κ`-filtered colimits in presentable quasicategories -/

/-- Every presentable quasicategory admits pullbacks (`IsCartesianFibration (arrowEndpoint X 1)`),
in any ambient universe `max (w + 1) v`. -/
theorem IsPresentableQuasicategory.isCartesianFibration_arrowTarget_forTopologicalLocalization
    {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X) :
    IsCartesianFibration (arrowEndpoint X 1) :=
  IsPresentableQuasicategory.isCartesianFibration_arrowTarget hX

/-- For an accessible reflective localization `L ⊣ G : P ⇄ X` where `G` preserves small
`κ`-filtered colimits and `P` has small universal colimits, every small `κ`-filtered shape `K`
has universal colimits in `X`. -/
private theorem hasUniversalColimitsOfShape_of_accessibleLocalization
    {P X K : SSet.{u}} [P.Quasicategory] [X.Quasicategory] [FunctorToTypes.Small.{w} K]
    {L : P ⟶ X} {G : X ⟶ P} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    {κ : Cardinal.{w}} (hCont : PreservesSmallKappaFilteredColimits.{u, w, w} G κ)
    (hK : IsKappaFiltered K κ)
    (hUnivP : HasUniversalColimitsOfShape K P)
    (hColimP : ∀ d : K ⟶ P, ∃ c, IsInfinityColimit d c)
    (hCartX : IsCartesianFibration (arrowEndpoint X 1))
    (hColimX : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c) :
    HasUniversalColimitsOfShape K X := by
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hAdj.op
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hCartX hColimX).2 ?_
  intro α hα hq
  let αG := α ≫ (ihom (Δ[1] : SSet.{u})).map G
  have hαG : IsCartesianTransformation αG :=
    hα.postcomp_of_preservesPullbacks fun c hc ↦ hAdj.isLimitDiagram_comp c hc
  have hqG : IsColimitDiagram (αG ≫ arrowEndpoint P 1) := by
    have heq : αG ≫ arrowEndpoint P 1 = (α ≫ arrowEndpoint X 1) ≫ G := by
      dsimp only [αG]
      rw [Category.assoc, arrowEndpoint_postcomp, Category.assoc]
    rw [heq]
    exact hCont hK (α ≫ arrowEndpoint X 1) hq
  have hpG : IsColimitDiagram (αG ≫ arrowEndpoint P 0) :=
    (hasUniversalColimitsOfShape_iff_cartesianTransformation hUnivP.1 hColimP).1 hUnivP αG hαG hqG
  have hpG' : IsColimitDiagram ((α ≫ arrowEndpoint X 0) ≫ G) := by
    have heq : αG ≫ arrowEndpoint P 0 = (α ≫ arrowEndpoint X 0) ≫ G := by
      dsimp only [αG]
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0 G, Category.assoc]
    rwa [← heq]
  have hpGL : IsColimitDiagram ((α ≫ arrowEndpoint X 0) ≫ G ≫ L) := by
    rw [← Category.assoc]
    exact hAdj.isColimitDiagram_comp _ hpG'
  exact (η.isColimitDiagram_comp_opCounit_iff hη hG (α ≫ arrowEndpoint X 0)).1 hpGL

/-- Every presentable quasicategory `X` has a small regular cardinal `κ` at which `X` is both
`κ`-accessible (`IsKappaAccessibleQuasicategory X κ`) and has universal `κ`-filtered colimits
(`HasUniversalColimitsOfShape K X` for every small `κ`-filtered simplicial set `K`). -/
theorem IsPresentableQuasicategory.exists_kappa_accessible_and_hasUniversalFilteredColimits
    {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X) :
    ∃ κ : Cardinal.{w}, κ.IsRegular ∧
      IsKappaAccessibleQuasicategory.{max (w + 1) v, w, w} X κ ∧
      ∀ (K : SSet.{max (w + 1) v}) [FunctorToTypes.Small.{w} K],
        IsKappaFiltered K κ → HasUniversalColimitsOfShape K X := by
  have hInd : IsIndPresentableQuasicategory.{w, v} X :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory X).1 hX
  obtain ⟨⟨κ, hκ, A, hA, e, he⟩, hColim⟩ := hInd
  let : A.Quasicategory := hA
  have hAcc : IsKappaAccessibleQuasicategory.{max (w + 1) v, w, w} X κ :=
    IsKappaAccessibleQuasicategoryInAmbient.isKappaAccessibleQuasicategory hκ ⟨A, hA, e, he⟩
  obtain ⟨g, -, -, L, hAdj, hG, hCont⟩ :=
    exists_accessiblePresheafReflector_of_indPresentation hκ he hColim
  have hCartX : IsCartesianFibration (arrowEndpoint X 1) := hX.isCartesianFibration_arrowTarget_forTopologicalLocalization
  refine ⟨κ, hκ, hAcc, fun K hKsmall hKf ↦ ?_⟩
  let P := PresheafAmbient.presheaves.{w, v} A
  let : P.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    (functorSimplicialSet_quasicategory _ _)
  have hUnivP : HasUniversalColimitsOfShape K P :=
    presheaves_hasSmallUniversalColimits.{w, v} A K
  have hColimP : ∀ d : K ⟶ P, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hcol⟩ := presheaves_admitsSmallColimits.{w, v} A d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa using hcol)⟩
  have hColimX : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hq, hcol⟩ := @hColim K hKsmall d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa using hcol)⟩
  exact hasUniversalColimitsOfShape_of_accessibleLocalization hAdj hG hCont hKf hUnivP
    hColimP hCartX hColimX

/-! ### Section 2: Small subobject posets and small monomorphism generation via `κ`-filtered colimits -/

/-- Internal helper: if `X` is `κ`-accessible with small colimits, pullbacks, universal
`κ`-filtered colimits, and small homotopy hom-sets, then `Subobject X U` is small for every
vertex `U : X _⦋0⦌`. -/
private theorem small_subobject_of_kappaFilteredUniversal
    {X : SSet.{u}} [X.Quasicategory] {κ : Cardinal.{w}}
    (hColim : PresheafAmbient.AdmitsSmallColimits.{w, u} X)
    (hAcc : IsKappaAccessibleQuasicategory.{u, w, w} X κ)
    (hCart : IsCartesianFibration (arrowEndpoint X 1))
    (hUnivK : ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K],
      IsKappaFiltered K κ → HasUniversalColimitsOfShape K X)
    (hHom : ∀ x y : X _⦋0⦌, Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y))
    (U : X _⦋0⦌) :
    Small.{w} (Subobject X U) := by
  obtain ⟨-, B, hB, hBs, f, -, -, hpres⟩ := hAcc
  let A : Set (X _⦋0⦌) := Set.range (f.app (op ⦋0⦌))
  let : Small.{w} (B _⦋0⦌) := hBs (op ⦋0⦌)
  let : Small.{w} A := small_range _
  let sig₀ (v : SubobjectVertex X U) (a : A) :
      Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) :=
    { g | ∃ k : HomotopyCategory.mk a.1 ⟶
        HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v.1),
        k ≫ homMk (overVertexEdgeStruct U v.1) = g }
  have hsig₀_mono {v₁ v₂ : SubobjectVertex X U} (hle : v₁ ≤ v₂) :
      ∀ a : A, sig₀ v₁ a ⊆ sig₀ v₂ a := by
    obtain ⟨eHom⟩ := hle
    intro a g ⟨k, hk⟩
    let F := overHomotopyFunctor U
    let iso₁ := eqToIso (overHomotopyFunctor_obj_mk U v₁.1)
    let iso₂ := eqToIso (overHomotopyFunctor_obj_mk U v₂.1)
    let m := (iso₁.inv ≫ F.map eHom ≫ iso₂.hom).left
    have hm_w : m ≫ homMk (overVertexEdgeStruct U v₂.1) = homMk (overVertexEdgeStruct U v₁.1) :=
      Over.w (iso₁.inv ≫ F.map eHom ≫ iso₂.hom)
    exact ⟨k ≫ m, by rw [Category.assoc, hm_w, hk]⟩
  have hsig₀_reflect {v₁ v₂ : SubobjectVertex X U}
      (hsub : ∀ a : A, sig₀ v₁ a ⊆ sig₀ v₂ a) : v₁ ≤ v₂ := by
    let m₁ := v₁.arrow
    let m₂ := v₂.arrow
    let m₁Edge := overVertexEdgeStruct U v₁.1
    let m₂Edge := overVertexEdgeStruct U v₂.1
    let V₁ : X _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v₁.1
    let V₂ : X _⦋0⦌ := (simplicialOvercategoryProjection (SSet.const U)).app (op ⦋0⦌) v₂.1
    have hm₁_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m₁) = V₁ := by
      dsimp only [m₁, SubobjectVertex.arrow]
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact m₁Edge.src_eq
    have hm₂_src : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ m₂) = V₂ := by
      dsimp only [m₂, SubobjectVertex.arrow]
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact m₂Edge.src_eq
    -- Pull back `m₂` along `m₁` to obtain a Cartesian edge `F₀ : Δ[1] ⟶ Fun(Δ¹, X)`.
    have hm₂_tgt : SSet.const (arrowVertex m₂) ≫ arrowEndpoint X 1 =
        stdSimplex.δ (0 : Fin 2) ≫ m₁ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        arrowEndpoint_app_zero_arrowVertex_one m₂, v₁.arrow_target, v₂.arrow_target]
    obtain ⟨F₀, hF₀_tgt, hF₀_base, hF₀_cart⟩ := hCart.2 m₁ (SSet.const (arrowVertex m₂)) hm₂_tgt
    let p₁ : (Δ[1] : SSet.{u}) ⟶ X :=
      edgeOfArrowVertex (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    have hF₀_v1 : F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex m₂ := by
      have h := congrArg SSet.yonedaEquiv hF₀_tgt
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
      exact h
    have hF₀_bot_src : (arrowEndpoint X 1).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = V₁ := by
      rw [← arrowSquare_endpoint_src F₀ 1, hF₀_base, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
      exact hm₁_src
    have hF₀_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = U := by
      rw [hF₀_v1, arrowEndpoint_app_zero_arrowVertex_one m₂, v₂.arrow_target]
    have hF₀_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
        (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₂ := by
      rw [hF₀_v1, arrowEndpoint_app_zero_arrowVertex_zero m₂, hm₂_src]
    have hp₁_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ p₁) = V₁ := by
      rw [← arrowEndpoint_app_zero_eq_one]
      exact hF₀_bot_src
    have hp₁_mono : p₁ ∈ monomorphismArrows X := by
      have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F₀)) = m₂ := by
        rw [hF₀_tgt, SSet.yonedaEquiv_const, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
          edgeOfArrowVertex_arrowVertex]
      have h0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F₀)) = p₁ := by
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
        rfl
      rw [← h0]
      exact isPullbackStableArrowClass_monomorphismArrows X F₀
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F₀).1 hF₀_cart)
        (h1.symm ▸ v₂.arrow_mem_monomorphismArrows)
    let P_src : X _⦋0⦌ :=
      (arrowEndpoint X 0).app (op ⦋0⦌) (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    let p₁Edge : Edge P_src V₁ :=
      (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).ofEq rfl hF₀_bot_src
    let Q : ObjectProperty X.HomotopyCategory := fun w ↦
      ∀ h : w ⟶ HomotopyCategory.mk V₁,
        ∃ k : w ⟶ HomotopyCategory.mk P_src, k ≫ homMk p₁Edge = h
    have hQ_pullback {w : X _⦋0⦌} (hQw : Q (HomotopyCategory.mk w))
        (E : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X)
        (hE_cart : IsCartesianEdge (arrowEndpoint X 1) E)
        (hE_tgt : stdSimplex.δ (0 : Fin 2) ≫ E = SSet.const (arrowVertex p₁))
        (hE_src_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = w) :
        IsIso (homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
      let qEdge := edgeOfArrowVertex (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have hEv1 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex p₁ := by
        have h := congrArg SSet.yonedaEquiv hE_tgt
        rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
        exact h
      have hq_mono : IsMonomorphism
          (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
        have h1 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) = p₁ := by
          rw [hE_tgt, SSet.yonedaEquiv_const, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
            edgeOfArrowVertex_arrowVertex]
        have h0 : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E)) = qEdge := by
          rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
          rfl
        have hm := isPullbackStableArrowClass_monomorphismArrows X E
          ((isCartesianEdge_arrowTarget_iff_isLimitDiagram E).1 hE_cart) (h1.symm ▸ hp₁_mono)
        rw [h0] at hm
        exact (isMonomorphism_congr_edge (Edge.mk' (SSet.yonedaEquiv qEdge)) _
          (arrowVertexEdge_edge_eq _).symm).1 hm
      have hE_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = P_src := by
        rw [hEv1, arrowVertex_edgeOfArrowVertex]
      have hE_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₁ := by
        rw [hEv1, arrowVertex_edgeOfArrowVertex]
        exact hF₀_bot_src
      let w' := (arrowEndpoint X 1).app (op ⦋0⦌) (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
      have hQw' : Q (HomotopyCategory.mk w') := by
        dsimp only [w']; rw [hE_src_tgt]; exact hQw
      obtain ⟨k, hk⟩ := hQw' (homMk (arrowSquareBotEdge E) ≫
        (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom)
      have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom ≫
          homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
          homMk p₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq p₁Edge
          (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
          (by
            change (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge = _
            rw [hEv1, arrowVertex_edgeOfArrowVertex])
          hE_top_tgt.symm hE_bot_tgt.symm
      have hcomm : 𝟙 (HomotopyCategory.mk w') ≫ homMk (arrowSquareBotEdge E) =
          (k ≫ (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom) ≫
            homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        rw [Category.id_comp, Category.assoc, hRightEq, ← Category.assoc, hk, Category.assoc]
        simp
      obtain ⟨sec, hsec, -⟩ := arrowSquare_pullback_exists_hom E hE_cart
        (𝟙 _) (k ≫ (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt.symm)).hom) hcomm
      exact ⟨sec, IsTruncatedMorphism.homMk_cancel hq_mono (by
        rw [Category.assoc, hsec, Category.comp_id, Category.id_comp]), hsec⟩
    have hQ_gen : ∀ a ∈ A, Q (HomotopyCategory.mk a) := by
      intro a ha h
      have h_in₁ : h ≫ homMk m₁Edge ∈ sig₀ v₁ ⟨a, ha⟩ := ⟨h, rfl⟩
      obtain ⟨r, hr⟩ := hsub ⟨a, ha⟩ h_in₁
      have hBotEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom ≫
          homMk (arrowSquareBotEdge F₀) =
          homMk m₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq m₁Edge (arrowSquareBotEdge F₀)
          (by
            change m₁Edge.edge = SSet.yonedaEquiv (F₀ ≫ arrowEndpoint X 1)
            rw [hF₀_base]
            dsimp only [m₁, SubobjectVertex.arrow]
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
          hF₀_bot_src.symm hF₀_bot_tgt.symm
      have hRightEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom ≫
          homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) =
          homMk m₂Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt.symm)).hom :=
        homMk_congr_edge_eq m₂Edge
          (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
          (by
            rw [hF₀_v1, arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
              edgeOfArrowVertex_arrowVertex]
            dsimp only [m₂, SubobjectVertex.arrow]
            exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
          hF₀_top_tgt.symm hF₀_bot_tgt.symm
      have hcomm : (h ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom) ≫
          homMk (arrowSquareBotEdge F₀) =
          (r ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom) ≫
            homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
        rw [Category.assoc, hBotEq, Category.assoc, hRightEq, ← Category.assoc, ← Category.assoc, hr]
      obtain ⟨χ, hχ, -⟩ := arrowSquare_pullback_exists_hom F₀ hF₀_cart
        (h ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom)
        (r ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt.symm)).hom) hcomm
      have hLeftEq : homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src)).hom = homMk p₁Edge := by
        have := homMk_congr_edge_eq
          (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
          p₁Edge rfl rfl hF₀_bot_src
        simpa using this.symm
      refine ⟨χ, ?_⟩
      rw [← hLeftEq, ← Category.assoc, hχ, Category.assoc]
      simp
    -- Present `V₁` as a small `κ`-filtered colimit of objects in `A` and pull back `p₁`.
    obtain ⟨K, hKsmall, hKf, d, c, hcd, hc, ⟨i⟩⟩ := hpres V₁
    let W : X _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
    obtain ⟨e_i, he_i⟩ : ∃ e : Edge W V₁, homMk e = i.hom :=
      exists_edge_of_homotopyCategory_hom i.hom
    let e_i_map : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e_i.edge
    have hp₁_tgt' : SSet.const (arrowVertex p₁) ≫ arrowEndpoint X 1 =
        stdSimplex.δ (0 : Fin 2) ≫ e_i_map := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        arrowEndpoint_app_zero_arrowVertex_one p₁, hp₁_tgt,
        SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e_i.tgt_eq]
    obtain ⟨E, hE_tgt, hE_base, hE_cart⟩ :=
      hCart.2 e_i_map (SSet.const (arrowVertex p₁)) hp₁_tgt'
    let f₀ : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
      stdSimplex.δ (1 : Fin 2) ≫ E
    have hf₀_tgt : f₀ ≫ arrowEndpoint X 1 = simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c := by
      rw [Category.assoc, hE_base]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e_i.src_eq]
      change W = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
      rw [SSet.yonedaEquiv_comp]; rfl
    have hColK : ∀ d' : K ⟶ X, ∃ q, IsInfinityColimit d' q := fun d' ↦ by
      obtain ⟨q, hq, hcol⟩ := @hColim K hKsmall d'
      exact ⟨(simplicialUndercategoryVertexEquiv d').symm ⟨q, hq⟩,
        (isInfinityColimit_iff_isColimitDiagram d' _).2 (by simpa using hcol)⟩
    obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex, hβ_src⟩ :=
      exists_isCartesianTransformation_isColimitDiagram (@hUnivK K hKsmall hKf) hColK hc f₀ hf₀_tgt
    have hBaseIso : ∀ k : K _⦋0⦌, IsIso (homMk
        (arrowVertexEdge ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ β).app (op ⦋0⦌) k))) := by
      intro k
      let R : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
        rightConeRadialEdge K k ≫ β
      have hR_cart : IsCartesianEdge (arrowEndpoint X 1) R :=
        (isCartesianTransformation_iff_cartesianEdges β).1 hβ_cart (rightConeRadialEdge K k)
      have hmatch : stdSimplex.δ (0 : Fin 2) ≫ R = stdSimplex.δ (1 : Fin 2) ≫ E := by
        change stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k ≫ β = _
        rw [← Category.assoc, δ_zero_rightConeRadialEdge]
        exact hβ_apex
      obtain ⟨H, hH_cart, hH_src, hH_tgt⟩ := isCartesianEdge_comp_simplex hR_cart hE_cart hmatch
      have hH_v0 : H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ β).app (op ⦋0⦌) k := by
        have h1 := congrArg SSet.yonedaEquiv hH_src
        have hL : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ H) =
            H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
          rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
        rw [← hL, h1]
        change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k ≫ β) = _
        rw [← Category.assoc, δ_one_rightConeRadialEdge, Category.assoc,
          SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      have hH_src_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
          (H.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
        rw [hH_v0]
        change ((simplicialRightConeDiagram.app K ≫ β) ≫ arrowEndpoint X 1).app (op ⦋0⦌) k = _
        rw [Category.assoc, hβ_tgt, hcd]
        rfl
      have hQk : Q (HomotopyCategory.mk (f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k))) :=
        hQ_gen _ ⟨d.app (op ⦋0⦌) k, rfl⟩
      have hiso := hQ_pullback hQk H hH_cart (hH_tgt.trans hE_tgt) hH_src_tgt
      rwa [hH_v0] at hiso
    have hApexIso : IsIso (homMk (arrowVertexEdge
        (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ β)))) :=
      isIso_apex_of_isColimitDiagram β hβ_src (hβ_tgt.symm ▸ hc) hBaseIso
    have hE_v0 : SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ β) =
        E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [hβ_apex]
      dsimp only [f₀]
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rw [hE_v0] at hApexIso
    have hEv1 : E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = arrowVertex p₁ := by
      have h1 := congrArg SSet.yonedaEquiv hE_tgt
      rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h1
      exact h1
    have hE_bot_src : (arrowEndpoint X 1).app (op ⦋0⦌)
        (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = W := by
      rw [← arrowSquare_endpoint_src E 1, hE_base, Equiv.apply_symm_apply, e_i.src_eq]
    have hE_bot_tgt : (arrowEndpoint X 1).app (op ⦋0⦌)
        (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = V₁ := by
      rw [hEv1, arrowVertex_edgeOfArrowVertex]
      exact hF₀_bot_src
    have hE_top_tgt : (arrowEndpoint X 0).app (op ⦋0⦌)
        (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = P_src := by
      rw [hEv1, arrowVertex_edgeOfArrowVertex]
    have hERightEq : (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt)).hom ≫ homMk p₁Edge =
        homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ≫
          (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom :=
      homMk_congr_edge_eq
        (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        p₁Edge
        (by
          change _ = (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).edge
          rw [hEv1, arrowVertex_edgeOfArrowVertex])
        hE_top_tgt hE_bot_tgt
    have hEBotEq : (eqToIso (congrArg HomotopyCategory.mk hE_bot_src.symm)).hom ≫
        homMk (arrowSquareBotEdge E) ≫
          (eqToIso (congrArg HomotopyCategory.mk hE_bot_tgt)).hom = homMk e_i := by
      have := homMk_congr_edge_eq e_i (arrowSquareBotEdge E)
        (by
          change e_i.edge = SSet.yonedaEquiv (E ≫ arrowEndpoint X 1)
          rw [hE_base, Equiv.apply_symm_apply])
        hE_bot_src.symm hE_bot_tgt.symm
      rw [← Category.assoc, this, Category.assoc]
      simp
    let sec : HomotopyCategory.mk V₁ ⟶ HomotopyCategory.mk P_src :=
      i.inv ≫ (eqToIso (congrArg HomotopyCategory.mk hE_bot_src.symm)).hom ≫
        inv (homMk (arrowVertexEdge (E.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) ≫
          homMk (arrowSquareTopEdge E) ≫
            (eqToIso (congrArg HomotopyCategory.mk hE_top_tgt)).hom
    have hsec : sec ≫ homMk p₁Edge = 𝟙 (HomotopyCategory.mk V₁) := by
      dsimp only [sec]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hERightEq,
        ← Category.assoc (homMk (arrowSquareTopEdge E)), ← arrowSquare_homMk_comm E,
        Category.assoc, IsIso.inv_hom_id_assoc, hEBotEq, he_i, Iso.inv_hom_id]
    have hF₀RightEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt)).hom ≫ homMk m₂Edge =
        homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom :=
      homMk_congr_edge_eq
        (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
        m₂Edge
        (by
          rw [hF₀_v1, arrowVertexEdge_edge_eq, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
            edgeOfArrowVertex_arrowVertex]
          dsimp only [m₂, SubobjectVertex.arrow]
          exact Equiv.apply_symm_apply SSet.yonedaEquiv _)
        hF₀_top_tgt hF₀_bot_tgt
    have hF₀LeftEq : homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
        homMk p₁Edge ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom := by
      have := homMk_congr_edge_eq p₁Edge
        (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) rfl rfl hF₀_bot_src.symm
      simpa using this
    have hF₀BotEq : (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom ≫
        homMk (arrowSquareBotEdge F₀) ≫
          (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom = homMk m₁Edge := by
      have := homMk_congr_edge_eq m₁Edge (arrowSquareBotEdge F₀)
        (by
          change m₁Edge.edge = SSet.yonedaEquiv (F₀ ≫ arrowEndpoint X 1)
          rw [hF₀_base]
          dsimp only [m₁, SubobjectVertex.arrow]
          exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm)
        hF₀_bot_src.symm hF₀_bot_tgt.symm
      rw [← Category.assoc, this, Category.assoc]
      simp
    let f₁₂ : HomotopyCategory.mk V₁ ⟶ HomotopyCategory.mk V₂ :=
      sec ≫ homMk (arrowSquareTopEdge F₀) ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt)).hom
    have hf₁₂ : f₁₂ ≫ homMk m₂Edge = homMk m₁Edge := by
      calc
        f₁₂ ≫ homMk m₂Edge
            = sec ≫ homMk (arrowSquareTopEdge F₀) ≫
                ((eqToIso (congrArg HomotopyCategory.mk hF₀_top_tgt)).hom ≫ homMk m₂Edge) := by
              simp only [f₁₂, Category.assoc]
        _ = sec ≫ (homMk (arrowSquareTopEdge F₀) ≫
              homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))) ≫
              (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom := by
              rw [hF₀RightEq]; simp only [Category.assoc]
        _ = sec ≫ (homMk (arrowVertexEdge (F₀.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ≫
              homMk (arrowSquareBotEdge F₀)) ≫
              (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom := by
              rw [arrowSquare_homMk_comm F₀]
        _ = (sec ≫ homMk p₁Edge) ≫ (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_src.symm)).hom ≫
              homMk (arrowSquareBotEdge F₀) ≫
              (eqToIso (congrArg HomotopyCategory.mk hF₀_bot_tgt)).hom := by
              rw [hF₀LeftEq]; simp only [Category.assoc]
        _ = homMk m₁Edge := by
              rw [hsec, Category.id_comp, hF₀BotEq]
    obtain ⟨e_f, he_f⟩ := exists_edge_of_homotopyCategory_hom f₁₂
    obtain ⟨e_slice, -⟩ := exists_edge_overcategoryVertex (he_f.symm ▸ hf₁₂)
    rw [overcategoryVertex_overVertexEdgeStruct, overcategoryVertex_overVertexEdgeStruct] at e_slice
    exact ⟨homMk e_slice⟩
  let sig : Subobject X U → ∀ a : A, Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) :=
    Quotient.lift sig₀ (fun v₁ v₂ hrel ↦ by
      funext a
      exact Set.Subset.antisymm (hsig₀_mono hrel.1 a) (hsig₀_mono hrel.2 a))
  have hsig_inj : Function.Injective sig := by
    intro c₁ c₂ heq
    induction c₁ using Quotient.inductionOn with | h v₁ =>
    induction c₂ using Quotient.inductionOn with | h v₂ =>
    apply Quotient.sound
    exact ⟨hsig₀_reflect fun a ↦ (congrFun heq a).subset,
      hsig₀_reflect fun a ↦ (congrFun heq a).symm.subset⟩
  let : ∀ a : A, Small.{w} (Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U)) := fun a ↦ by
    let := hHom a.1 U
    exact small_of_injective
      (f := fun s : Set (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U) ↦
        (equivShrink.{w} (HomotopyCategory.mk a.1 ⟶ HomotopyCategory.mk U)) '' s)
      (Set.image_injective.2 (equivShrink _).injective)
  exact small_of_injective hsig_inj

/-- **Small monomorphism generation for every presentable quasicategory (without universal
colimits).** In any presentable quasicategory `X`, every topological strongly saturated class `S`
of morphisms is generated as a strongly saturated class by a small subset `S₀ ⊆ S` consisting of
monomorphisms. -/
theorem IsTopologicalStronglySaturated.exists_small_monomorphism_generators_of_isPresentableQuasicategory
    {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    {S : Set ((Δ[1] : SSet.{max (w + 1) v}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{max (w + 1) v, w} S) :
    ∃ S₀ : Set ((Δ[1] : SSet.{max (w + 1) v}) ⟶ X),
      Small.{w} S₀ ∧ S₀ ⊆ S ∧ S₀ ⊆ monomorphismArrows X ∧
        stronglySaturatedClosure.{max (w + 1) v, w} S₀ = S := by
  obtain ⟨κ, -, hAcc, hUnivK⟩ :=
    hX.exists_kappa_accessible_and_hasUniversalFilteredColimits
  have hColim : PresheafAmbient.AdmitsSmallColimits.{w, max (w + 1) v} X := hX.2
  have hCart : IsCartesianFibration (arrowEndpoint X 1) := hX.isCartesianFibration_arrowTarget_forTopologicalLocalization
  have hHom : ∀ x y : X _⦋0⦌, Small.{w} (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :=
    fun x y ↦ small_hom_of_isEssentiallySmallSpace (hX.1.1 x y)
  obtain ⟨-, B, hB, hBs, f, -, -, hpres⟩ := id hAcc
  let A : Set (X _⦋0⦌) := Set.range (f.app (op ⦋0⦌))
  let : Small.{w} (B _⦋0⦌) := hBs (op ⦋0⦌)
  let : Small.{w} A := small_range _
  have hSub : ∀ U ∈ A, Small.{w} (Subobject X U) := fun U _ ↦
    small_subobject_of_kappaFilteredUniversal hColim hAcc hCart hUnivK hHom U
  let Sub₀ (U : A) : Set (Subobject X U.1) :=
    { c | ∃ v : SubobjectVertex X U.1,
        toAntisymmetrization (· ≤ ·) v = c ∧ v.arrow ∈ S }
  let rep (p : Σ U : A, Sub₀ U) : (Δ[1] : SSet.{max (w + 1) v}) ⟶ X :=
    p.2.2.choose.arrow
  let S₀ : Set ((Δ[1] : SSet.{max (w + 1) v}) ⟶ X) := Set.range rep
  have hS₀_small : Small.{w} S₀ := by
    let : ∀ U : A, Small.{w} (Sub₀ U) := fun U ↦ by
      let := hSub U.1 U.2
      exact inferInstance
    exact small_range rep
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨p, rfl⟩
    exact p.2.2.choose_spec.2
  have hS₀_mono : S₀ ⊆ monomorphismArrows X := by
    rintro _ ⟨p, rfl⟩
    exact p.2.2.choose.arrow_mem_monomorphismArrows
  let S' := stronglySaturatedClosure.{max (w + 1) v, w} S₀
  have hS'_sat : IsStronglySaturated.{max (w + 1) v, w} S' :=
    isStronglySaturated_stronglySaturatedClosure S₀
  have hS'_sub : S' ⊆ S := (stronglySaturatedClosure_subset_iff hS.stronglySaturated).2 hS₀_sub
  -- Every monomorphism in `S` with target in `A` belongs to `S'`.
  have hGenA : ∀ U ∈ A, ∀ g : (Δ[1] : SSet.{max (w + 1) v}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ g) = U →
      g ∈ monomorphismArrows X → g ∈ S → g ∈ S' := by
    intro U hU g hg_tgt hg_mono hgS
    let v : SubobjectVertex X U := SubobjectVertex.ofArrow g hg_tgt hg_mono
    have hv_arrow : v.arrow = g := SubobjectVertex.arrow_ofArrow g hg_tgt hg_mono
    let c : Subobject X U := toAntisymmetrization (· ≤ ·) v
    have hc : c ∈ Sub₀ ⟨U, hU⟩ := ⟨v, rfl, hv_arrow.symm ▸ hgS⟩
    let p : Σ U : A, Sub₀ U := ⟨⟨U, hU⟩, ⟨c, hc⟩⟩
    have hrep_mem : rep p ∈ S' := subset_stronglySaturatedClosure S₀ ⟨p, rfl⟩
    have hEq : toAntisymmetrization (· ≤ ·) v =
        toAntisymmetrization (· ≤ ·) p.2.2.choose := p.2.2.choose_spec.1.symm
    rw [← hv_arrow]
    exact (hS'_sat.mem_iff_of_subobject_eq hEq).2 hrep_mem
  -- Every monomorphism `m` in `S` belongs to `S'` via a small `κ`-filtered presentation of its
  -- target `U`.
  have hMono_sub : S ∩ monomorphismArrows X ⊆ S' := by
    intro m ⟨hmS, hm_mono⟩
    let U : X _⦋0⦌ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ m)
    obtain ⟨K, hKsmall, hKf, d, c, hcd, hc, ⟨i⟩⟩ := hpres U
    let W : X _⦋0⦌ := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
    obtain ⟨e_i, he_i⟩ : ∃ e : Edge W U, homMk e = i.hom :=
      exists_edge_of_homotopyCategory_hom i.hom
    let e_i_map : (Δ[1] : SSet.{max (w + 1) v}) ⟶ X := SSet.yonedaEquiv.symm e_i.edge
    have hm_tgt : SSet.const (arrowVertex m) ≫ arrowEndpoint X 1 =
        stdSimplex.δ (0 : Fin 2) ≫ e_i_map := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        arrowEndpoint_app_zero_arrowVertex_one m,
        SSet.stdSimplex.yonedaEquiv_δ_comp (g := e_i_map), Equiv.apply_symm_apply, e_i.tgt_eq]
    obtain ⟨E, hE_tgt, hE_base, hE_cart⟩ :=
      hCart.2 e_i_map (SSet.const (arrowVertex m)) hm_tgt
    let f₀ : (Δ[0] : SSet.{max (w + 1) v}) ⟶ (ihom (Δ[1] : SSet.{max (w + 1) v})).obj X :=
      stdSimplex.δ (1 : Fin 2) ≫ E
    let m' : (Δ[1] : SSet.{max (w + 1) v}) ⟶ X := edgeOfArrowVertex (SSet.yonedaEquiv f₀)
    have hE_src_eq : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ E)) = m' :=
      rfl
    have hE_tgt_eq : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ E)) = m := by
      rw [hE_tgt, SSet.yonedaEquiv_const, ← edgeOfArrowVertex_eq_arrowVertexEquiv,
        edgeOfArrowVertex_arrowVertex]
    have hm'_mono : m' ∈ monomorphismArrows X := by
      rw [← hE_src_eq]
      exact isPullbackStableArrowClass_monomorphismArrows X E
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram E).1 hE_cart) (hE_tgt_eq.symm ▸ hm_mono)
    have hm'_S : m' ∈ S := by
      rw [← hE_src_eq]
      exact hS.pullbackStable E
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram E).1 hE_cart) (hE_tgt_eq.symm ▸ hmS)
    have hf₀_tgt : f₀ ≫ arrowEndpoint X 1 = simplicialJoinInr K (Δ[0] : SSet.{max (w + 1) v}) ≫ c := by
      rw [Category.assoc, hE_base]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e_i.src_eq]
      change W = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
      rw [SSet.yonedaEquiv_comp]; rfl
    have hColK : ∀ d' : K ⟶ X, ∃ q, IsInfinityColimit d' q := fun d' ↦ by
      obtain ⟨q, hq, hcol⟩ := @hColim K hKsmall d'
      exact ⟨(simplicialUndercategoryVertexEquiv d').symm ⟨q, hq⟩,
        (isInfinityColimit_iff_isColimitDiagram d' _).2 (by simpa using hcol)⟩
    obtain ⟨β, hβ_cart, hβ_tgt, hβ_apex, hβ_src⟩ :=
      exists_isCartesianTransformation_isColimitDiagram (@hUnivK K hKsmall hKf) hColK hc f₀ hf₀_tgt
    have hβ_colim : IsColimitDiagram β :=
      isColimitDiagram_arrow_of_endpoints β hβ_src (hβ_tgt.symm ▸ hc)
    have hBase : ∀ k : K _⦋0⦌,
        edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ S' := by
      intro k
      let F : (Δ[1] : SSet.{max (w + 1) v}) ⟶ (ihom (Δ[1] : SSet.{max (w + 1) v})).obj X :=
        rightConeRadialEdge K k ≫ β
      have hF_lim : IsLimitDiagram (arrowCoherentSquare F) := hβ_cart (rightConeRadialEdge K k)
      have hF_tgt : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) = m' := by
        change arrowVertexEquiv X (SSet.yonedaEquiv
          (stdSimplex.δ (0 : Fin 2) ≫ rightConeRadialEdge K k ≫ β)) = m'
        rw [← Category.assoc, δ_zero_rightConeRadialEdge, hβ_apex]
        rfl
      have hF_src : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
          edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) := by
        change arrowVertexEquiv X (SSet.yonedaEquiv
          (stdSimplex.δ (1 : Fin 2) ≫ rightConeRadialEdge K k ≫ β)) = _
        rw [← Category.assoc, δ_one_rightConeRadialEdge, Category.assoc, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const]
        rfl
      have hk_mono : edgeOfArrowVertex
          ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ monomorphismArrows X := by
        rw [← hF_src]
        exact isPullbackStableArrowClass_monomorphismArrows X F hF_lim (hF_tgt.symm ▸ hm'_mono)
      have hk_S : edgeOfArrowVertex
          ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ S := by
        rw [← hF_src]
        exact hS.pullbackStable F hF_lim (hF_tgt.symm ▸ hm'_S)
      have hk_tgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
          edgeOfArrowVertex ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k)) =
          f.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) := by
        rw [← arrowEndpoint_app_zero_eq_one]
        change ((simplicialRightConeDiagram.app K ≫ β) ≫ arrowEndpoint X 1).app (op ⦋0⦌) k = _
        rw [Category.assoc, hβ_tgt, hcd]
        rfl
      exact hGenA _ ⟨d.app (op ⦋0⦌) k, rfl⟩ _ hk_tgt hk_mono hk_S
    have hm'_mem : m' ∈ S' := by
      have hMem : edgeOfArrowVertex (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) ∈ S' :=
        hS'_sat.colimit hKsmall hβ_colim hBase
      have hβ_vert : β.app (op ⦋0⦌) (simplicialRightConeVertex K) = SSet.yonedaEquiv f₀ := by
        have h := congrArg SSet.yonedaEquiv hβ_apex
        exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) β).symm.trans h
      rwa [hβ_vert] at hMem
    -- Since `E` is a Cartesian edge over the isomorphism `e_i`, `E` is an isomorphism in the
    -- arrow homotopy category, so `m' ∈ S'` implies `m ∈ S'`.
    let : InnerFibration (arrowEndpoint X 1) := arrowTarget_innerFibration
    let : ((ihom (Δ[1] : SSet.{max (w + 1) v})).obj X).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let eE : Edge (SSet.yonedaEquiv f₀) (arrowVertex m) :=
      Edge.mk (SSet.yonedaEquiv E)
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp])
        (by rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hE_tgt, SSet.yonedaEquiv_const])
    have heE_iso : IsIso (homMk eE) := by
      refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) eE).2
        ⟨?_, ?_⟩
      · rw [isPCartesianEdge_iff_shared]
        change LeanFormalizations.Quasicategories.IsCartesianEdge (arrowEndpoint X 1)
          (SSet.yonedaEquiv.symm (SSet.yonedaEquiv E))
        rw [Equiv.symm_apply_apply]
        exact (isCartesianEdge_iff_shared _ _).1 hE_cart
      · have hMapEq : (eE.map (arrowEndpoint X 1)).edge = e_i.edge := by
          change (arrowEndpoint X 1).app _ (SSet.yonedaEquiv E) = _
          rw [← SSet.yonedaEquiv_comp, hE_base, Equiv.apply_symm_apply]
        have hsrc : (arrowEndpoint X 1).app (op ⦋0⦌) (SSet.yonedaEquiv f₀) = W := by
          rw [← SSet.yonedaEquiv_comp, hf₀_tgt, SSet.yonedaEquiv_comp]; rfl
        have htgt : (arrowEndpoint X 1).app (op ⦋0⦌) (arrowVertex m) = U :=
          arrowEndpoint_app_zero_arrowVertex_one m
        have hEq := homMk_congr_edge_eq (eE.map (arrowEndpoint X 1)) e_i hMapEq hsrc htgt
        have hIsoBase : IsIso (homMk e_i) := he_i.symm ▸ inferInstance
        have : homMk (eE.map (arrowEndpoint X 1)) =
            (eqToIso (congrArg HomotopyCategory.mk hsrc)).hom ≫ homMk e_i ≫
              (eqToIso (congrArg HomotopyCategory.mk htgt)).inv := by
          rw [← Category.assoc, hEq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        rw [this]
        infer_instance
    have hArrowEq : arrowVertex m' = SSet.yonedaEquiv f₀ := arrowVertex_edgeOfArrowVertex _
    let isoArrow : HomotopyCategory.mk (arrowVertex m') ≅ HomotopyCategory.mk (arrowVertex m) :=
      eqToIso (congrArg HomotopyCategory.mk hArrowEq) ≪≫ asIso (homMk eE)
    exact hS'_sat.mem_of_isEdgeRetract ⟨Retract.ofIso isoArrow.symm⟩ hm'_mem
  have hS_sub : S ⊆ S' := by
    rw [← hS.stronglySaturatedClosure_inter_monomorphisms]
    exact (stronglySaturatedClosure_subset_iff hS'_sat).2 hMono_sub
  exact ⟨S₀, hS₀_small, hS₀_sub, hS₀_mono, Set.Subset.antisymm hS'_sub hS_sub⟩

/-- Every topological strongly saturated class in a presentable quasicategory is of small
generation (`IsSmallGeneratedStronglySaturated`), without assuming universal colimits. -/
theorem IsTopologicalStronglySaturated.isSmallGeneratedStronglySaturated_of_isPresentableQuasicategory
    {X : SSet.{max (w + 1) v}} [X.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    {S : Set ((Δ[1] : SSet.{max (w + 1) v}) ⟶ X)}
    (hS : IsTopologicalStronglySaturated.{max (w + 1) v, w} S) :
    IsSmallGeneratedStronglySaturated.{max (w + 1) v, w} S := by
  obtain ⟨S₀, hSmall, hSub, -, hGen⟩ :=
    hS.exists_small_monomorphism_generators_of_isPresentableQuasicategory hX
  exact ⟨S₀, hSmall, hSub, hGen⟩

/-! ### Section 3: Unconditional HTT Corollary 6.2.1.6 -/

/-- Accessibility part of **HTT Corollary 6.2.1.6**, for every presentable quasicategory `X`
(without assuming universal colimits): for any fully faithful right adjoint `G` of a topological
localization `L : X ⟶ Y`, there is a small regular cardinal `κ` at which `G`, `L`, and `L ≫ G`
preserve small `κ`-filtered colimits. -/
theorem IsPresentableQuasicategory.isAccessible_topologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    {L : X ⟶ Y} {G : Y ⟶ X} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    ∃ κ : Cardinal.{w},
      IsSmallKappaContinuous.{max (w + 1) v, w, w} G κ ∧
      IsSmallKappaContinuous.{max (w + 1) v, w, w} L κ ∧
      IsSmallKappaContinuous.{max (w + 1) v, w, w} (L ≫ G) κ := by
  have hSmallGen := hTop.2.isSmallGeneratedStronglySaturated_of_isPresentableQuasicategory hX
  obtain ⟨⟨-, κ₀, hAcc⟩, hColim⟩ := hX
  obtain ⟨κ, -, h⟩ :=
    isSmallKappaContinuous_of_isSmallGeneratedStronglySaturated hAdj hG hAcc hColim hSmallGen
  exact ⟨κ, h⟩

/-- **HTT Corollary 6.2.1.6 (unconditional).** Every topological localization `L : X ⟶ Y` of a
presentable quasicategory `X` is left exact and accessible, with no universality assumption on
colimits in `X`. -/
theorem IsPresentableQuasicategory.isAccessible_and_isLeftExact_topologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    {L : X ⟶ Y} (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    IsLeftExact L ∧
      ∀ G : Y ⟶ X, IsQuasicategoryLeftAdjoint L G → SimplicialMap.IsFullyFaithful G →
        ∃ κ : Cardinal.{w},
          IsSmallKappaContinuous.{max (w + 1) v, w, w} G κ ∧
          IsSmallKappaContinuous.{max (w + 1) v, w, w} L κ ∧
          IsSmallKappaContinuous.{max (w + 1) v, w, w} (L ≫ G) κ :=
  ⟨hX.isLeftExact_of_isTopologicalLocalization L hTop, fun _ hAdj hG ↦
    hX.isAccessible_topologicalLocalization hAdj hG hTop⟩

/-- **HTT Corollary 6.2.1.6 (unconditional, `IsKappaContinuousOfSize` variant).** Every
topological localization `L : X ⟶ Y` of a presentable quasicategory `X` is left exact and
admits a fully faithful right adjoint `G` such that `L ≫ G` is `κ`-continuous for some small
regular cardinal `κ`. -/
theorem IsPresentableQuasicategory.isAccessibleOfSize_and_isLeftExact_topologicalLocalization
    {X Y : SSet.{max (w + 1) v}} [X.Quasicategory] [Y.Quasicategory]
    (hX : IsPresentableQuasicategory.{w, max (w + 1) v} X)
    {L : X ⟶ Y} (hTop : IsTopologicalLocalization.{max (w + 1) v, w} L) :
    IsLeftExact L ∧
      ∃ G : Y ⟶ X, IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∃ κ : Cardinal.{w}, IsKappaContinuousOfSize.{w, max (w + 1) v} (L ≫ G) κ := by
  obtain ⟨hLex, hAcc⟩ := hX.isAccessible_and_isLeftExact_topologicalLocalization hTop
  obtain ⟨G, hAdj, hG⟩ := hTop.1
  obtain ⟨κ, -, -, hLG⟩ := hAcc G hAdj hG
  exact ⟨hLex, G, hAdj, hG, κ, hLG.toIsKappaContinuousOfSize⟩

end

end HigherToposTheory
