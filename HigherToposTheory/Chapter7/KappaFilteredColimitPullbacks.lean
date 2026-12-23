module

public import HigherToposTheory.Chapter5.KappaFilteredColimitObjects
public import HigherToposTheory.Chapter6.FiniteLimitsFromPullbacks
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import HigherToposTheory.Chapter5.CompactFilteredLifts
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter7.FilteredColimitPullbacks
import all HigherToposTheory.Chapter6.SlicePullbackSquares

/-!
# Finite limits of filtered colimits of compact objects

Let `X` be an ∞-category with small colimits and finite limits in which `κ`-filtered colimits are
left exact and small colimits are universal, for example an ∞-topos.

* `IsKappaCompactObject.exists_colimitDiagram_pullback`: let `s` be the colimit of a `κ`-filtered
  diagram `c`, and let `x ⟶ s ⟵ y` where `x` and `y` are `κ`-compact. Then `x ×_s y` is a
  `κ`-filtered colimit of pullbacks `x ×_{c k} y`.
* `IsColimitDiagram.exists_colimitDiagram_pullback`: universality of colimits along one morphism,
  as a colimit cone whose values are pullbacks.
* `isStableUnderFiniteLimits_kappaFilteredColimitObjects`: let `g : B ⟶ X` be fully faithful with
  `B` small, with values in the `κ`-compact objects, and suppose that its essential image is stable
  under `κ`-small colimits and under finite limits. Then the class of the `κ`-filtered colimits of
  values of `g` is stable under finite limits.

The last statement is a step of the proof of [HTT Proposition
6.3.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=654). The source writes a cospan of
`κ`-filtered colimits as a `κ`-filtered colimit of cospans of values of `g`. Here the three objects
of the cospan `x ⟶ s ⟵ y` are treated one after the other. If `x` and `y` are values of `g`, then
the first statement applies. The general case follows by universality of colimits, since the class
is stable under small colimits.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open MonoidalClosed (pre curry uncurry)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.SliceClassification (swapFamily swapFamily_evaluation swapFamily_app
  isCartesianFibration_arrowEndpoint_functor isPullbackSquare_evaluation)
open LeanFormalizations.Quasicategories (arrowEndpoint fixedSourceArrows fixedSourceArrowsInclusion
  fixedSourceArrowsTarget)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

section Family

variable {T X : SSet.{v}} {x : X _⦋0⦌}

/-- A family `Φ` of arrows with constant source `x`, as an edge from the constant functor at `x`
to the functor `q` of the targets. -/
private def familyEdge (Φ : T ⟶ fixedSourceArrows x) {q : T ⟶ X}
    (hq : Φ ≫ fixedSourceArrowsTarget x = q) :
    Edge (functionSpaceVertexEquiv T X (SSet.const x)) (functionSpaceVertexEquiv T X q) :=
  (Edge.mk' (SSet.yonedaEquiv (swapFamily (Φ ≫ fixedSourceArrowsInclusion x)))).ofEq
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, swapFamily_app]
      refine congrArg _ ((Category.assoc _ _ _).trans ?_)
      exact (congrArg (Φ ≫ ·) (fixedSourceArrowsInclusion_comp_arrowEndpoint x)).trans
        (SSet.comp_const _ _))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, swapFamily_app]
      exact congrArg _ ((Category.assoc _ _ _).trans hq))

private theorem familyEdge_map_edge (Φ : T ⟶ fixedSourceArrows x) {q : T ⟶ X}
    (hq : Φ ≫ fixedSourceArrowsTarget x = q) (t : T _⦋0⦌) :
    ((familyEdge Φ hq).map (evalAtVertex t X)).edge =
      (arrowVertexEdge ((Φ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) t)).edge := by
  change (evalAtVertex t X).app (op ⦋1⦌)
    (SSet.yonedaEquiv (swapFamily (Φ ≫ fixedSourceArrowsInclusion x))) = _
  rw [← SSet.yonedaEquiv_comp, swapFamily_evaluation, ← arrowVertexEdge_functionSpaceVertex,
    Equiv.apply_symm_apply]

end Family

/-- Evaluation of a pullback square of functors, with prescribed sides. -/
private theorem isPullbackObject_evaluation {T X : SSet.{v}} [X.Quasicategory]
    (hX : IsCartesianFibration (arrowEndpoint X 1))
    {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ (ihom T).obj X} (hs : IsPullbackSquare s)
    {W A B Q : ((ihom T).obj X) _⦋0⦌} {WA : Edge W A} {WB : Edge W B} {AQ : Edge A Q}
    {BQ : Edge B Q} (h : IsSquareWithSides s WA WB AQ BQ) (t : T _⦋0⦌) {a b c : X _⦋0⦌}
    (ac : Edge a c) (bc : Edge b c) (hac : ac.edge = (AQ.map (evalAtVertex t X)).edge)
    (hbc : bc.edge = (BQ.map (evalAtVertex t X)).edge) :
    IsPullbackObject (homMk ac) (homMk bc) ((evalAtVertex t X).app (op ⦋0⦌) W) := by
  have ha : (evalAtVertex t X).app (op ⦋0⦌) A = a := by
    rw [← ac.src_eq, hac]; exact (AQ.map (evalAtVertex t X)).src_eq.symm
  have hb : (evalAtVertex t X).app (op ⦋0⦌) B = b := by
    rw [← bc.src_eq, hbc]; exact (BQ.map (evalAtVertex t X)).src_eq.symm
  exact (isPullbackSquare_evaluation hX hs t).isPullbackObject
    ((h.comp (evalAtVertex t X)).of_edge_eq (xa' := (WA.map (evalAtVertex t X)).ofEq rfl ha)
      (xb' := (WB.map (evalAtVertex t X)).ofEq rfl hb) rfl rfl hac hbc)

/-- The arrow at a vertex of a family of arrows with constant source. -/
private def familyArrow {T X : SSet.{v}} {x : X _⦋0⦌} (Φ : T ⟶ fixedSourceArrows x) {q : T ⟶ X}
    (hq : Φ ≫ fixedSourceArrowsTarget x = q) (t : T _⦋0⦌) : Edge x (q.app (op ⦋0⦌) t) :=
  (arrowVertexEdge ((Φ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) t)).ofEq
    (by
      have h := congrArg (fun k : T ⟶ X ↦ k.app (op ⦋0⦌) t) ((Category.assoc _ _ _).trans
        (congrArg (Φ ≫ ·) (fixedSourceArrowsInclusion_comp_arrowEndpoint x)))
      exact h.trans ((congrArg (fun k : T ⟶ X ↦ k.app (op ⦋0⦌) t) (SSet.comp_const _ _)).trans
        (constMap_app_vertex x t)))
    (congrArg (fun k : T ⟶ X ↦ k.app (op ⦋0⦌) t) ((Category.assoc _ _ _).trans hq))

private theorem rightConePoint_map {J K : SSet.{v}} (h : J ⟶ K) :
    simplicialJoinInr J Δ[0] ≫ simplicialRightConeFunctor.map h = simplicialJoinInr K Δ[0] :=
  (simplicialJoinInr_naturality h (𝟙 (Δ[0] : SSet.{v}))).trans (Category.id_comp _)

private theorem rightConeVertex_map {J K : SSet.{v}} (h : J ⟶ K) :
    (simplicialRightConeFunctor.map h).app (op ⦋0⦌) (simplicialRightConeVertex J) =
      simplicialRightConeVertex K :=
  (SSet.yonedaEquiv_comp (simplicialJoinInr J Δ[0]) (simplicialRightConeFunctor.map h)).symm.trans
    (congrArg SSet.yonedaEquiv (rightConePoint_map h))

/-- **Pullbacks of compact objects over a filtered colimit.** Suppose that `X` has finite limits and
that `κ`-filtered colimits in `X` are left exact. Let `c` be a `κ`-filtered colimit cone, and let
`x` and `y` be `κ`-compact objects over its apex. Then the pullback of `x` and `y` over the apex is
a `κ`-filtered colimit of pullbacks of `x` and `y` over objects of the base of `c`. -/
theorem IsKappaCompactObject.exists_colimitDiagram_pullback {X K : SSet.{v}} [X.Quasicategory]
    {κ : Cardinal.{w}} (hlim : AdmitsFiniteColimits X.op)
    (hL : ∀ (J : SSet.{v}) [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      Nonempty (LeftExactColimit J X))
    [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ) (c : simplicialRightCone K ⟶ X)
    (hc : IsColimitDiagram c) {x y s : X _⦋0⦌} (hx : IsKappaCompactObject.{v, w, u} κ x)
    (hy : IsKappaCompactObject.{v, w, u} κ y)
    (hs : simplicialRightConePoint.app K ≫ c = SSet.const s)
    (e : Edge x s) (f : Edge y s) :
    ∃ (J : SSet.{v}) (_ : FunctorToTypes.Small.{u} J) (_ : IsKappaFiltered J κ)
      (W : simplicialRightCone J ⟶ X), IsColimitDiagram W ∧
        IsPullbackObject (homMk e) (homMk f) (colimitConeApex W) ∧
          ∀ j : J _⦋0⦌, ∃ (k : K _⦋0⦌)
            (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk
              ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
            (ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk
              ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)),
            IsPullbackObject φ ψ ((simplicialRightConeDiagram.app J ≫ W).app (op ⦋0⦌) j) := by
  obtain ⟨J₁, _, hJ₁, h₁, hh₁, Φ₁, e', hΦ₁, he', hee'⟩ :=
    hx.exists_fixedSourceArrows_lift hK c hc hs e
  let c₁ : simplicialRightCone J₁ ⟶ X := simplicialRightConeFunctor.map h₁ ≫ c
  have hc₁ : IsColimitDiagram c₁ := (hh₁.isColimitDiagram_reindex_iff c).2 hc
  have hs₁ : simplicialRightConePoint.app J₁ ≫ c₁ = SSet.const s :=
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c) (rightConePoint_map h₁))).trans hs
  obtain ⟨J, _, hJ, h₂, hh₂, Φ₂, f', hΦ₂, hf', hff'⟩ :=
    hy.exists_fixedSourceArrows_lift hJ₁ c₁ hc₁ hs₁ f
  let T : SSet.{v} := simplicialRightCone J
  let q : T ⟶ X := simplicialRightConeFunctor.map h₂ ≫ c₁
  have hq : IsColimitDiagram q := (hh₂.isColimitDiagram_reindex_iff c₁).2 hc₁
  let Ψ : T ⟶ fixedSourceArrows x := simplicialRightConeFunctor.map h₂ ≫ Φ₁
  have hΨ : Ψ ≫ fixedSourceArrowsTarget x = q :=
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hΦ₁)
  have hX := isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hlim
  have := functorSimplicialSet_quasicategory T X
  have : ((ihom T).obj X).Quasicategory := functorSimplicialSet_quasicategory T X
  obtain ⟨W, WA, WB, S, hS, hsq⟩ := exists_isPullbackSquare_isSquareWithSides
    (isCartesianFibration_arrowEndpoint_functor hX T) (familyEdge Ψ hΨ) (familyEdge Φ₂ hΦ₂)
  obtain ⟨L⟩ := hL J hJ
  have hconst (z : X _⦋0⦌) : colimitConeObjects J X
      (HomotopyCategory.mk (functionSpaceVertexEquiv T X (SSet.const z))) := by
    refine (congrArg IsColimitDiagram (Equiv.symm_apply_apply _ _)).mpr ?_
    exact isColimitDiagram_const_of_isWeaklyContractible hJ.isWeaklyContractible z
  have hW : IsColimitDiagram ((functionSpaceVertexEquiv T X).symm W) :=
    (L.isStableUnderFiniteLimits_colimitConeObjects hlim).prop_of_isPullbackObject
      (hS.isPullbackObject hsq) (hconst x) (hconst y)
      ((congrArg IsColimitDiagram (Equiv.symm_apply_apply _ _)).mpr hq)
  have hval (t : T _⦋0⦌) : ((functionSpaceVertexEquiv T X).symm W).app (op ⦋0⦌) t =
      (evalAtVertex t X).app (op ⦋0⦌) W := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
  refine ⟨J, inferInstance, hJ, (functionSpaceVertexEquiv T X).symm W, hW, ?_, fun j ↦ ?_⟩
  · have hapex : colimitConeApex ((functionSpaceVertexEquiv T X).symm W) =
        (evalAtVertex (simplicialRightConeVertex J) X).app (op ⦋0⦌) W :=
      (SSet.yonedaEquiv_comp (simplicialJoinInr J Δ[0]) _).trans (hval _)
    rw [hapex, ← hee', ← hff']
    refine isPullbackObject_evaluation hX hS hsq _ e' f' ?_ ?_
    · rw [familyEdge_map_edge, he']
      have h : (Φ₁ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) (simplicialRightConeVertex J₁) =
          (Ψ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌) (simplicialRightConeVertex J) :=
        congrArg ((Φ₁ ≫ fixedSourceArrowsInclusion x).app (op ⦋0⦌)) (rightConeVertex_map h₂).symm
      rw [h]
    · rw [familyEdge_map_edge, hf']
  · let t : T _⦋0⦌ := (simplicialJoinInl J Δ[0]).app (op ⦋0⦌) j
    have ht : q.app (op ⦋0⦌) t = (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)
        (h₁.app (op ⦋0⦌) (h₂.app (op ⦋0⦌) j)) := by
      have h : simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map h₂ ≫
          simplicialRightConeFunctor.map h₁ = (h₂ ≫ h₁) ≫ simplicialRightConeDiagram.app K := by
        rw [← Functor.map_comp]
        exact (simplicialRightConeDiagram.naturality (h₂ ≫ h₁)).symm
      exact congrArg (c.app (op ⦋0⦌)) (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) j)
    refine ⟨h₁.app (op ⦋0⦌) (h₂.app (op ⦋0⦌) j), homMk ((familyArrow Ψ hΨ t).ofEq rfl ht),
      homMk ((familyArrow Φ₂ hΦ₂ t).ofEq rfl ht), ?_⟩
    refine (congrArg (IsPullbackObject _ _) (hval t)).mpr ?_
    exact isPullbackObject_evaluation hX hS hsq t _ _ (familyEdge_map_edge Ψ hΨ t).symm
      (familyEdge_map_edge Φ₂ hΦ₂ t).symm

/-- **Universality of colimits, along one morphism.** Let `c` be a colimit cone with apex `x`, of a
shape for which colimits are universal, and let `p : P ⟶ x`. Then `P` is the apex of a colimit cone
whose value at every object `k` of the base is the pullback of `P` along `c k ⟶ x`. -/
theorem IsColimitDiagram.exists_colimitDiagram_pullback {X K : SSet.{v}} [X.Quasicategory]
    (hU : HasUniversalColimitsOfShape K X) (hColim : ∀ d : K ⟶ X, ∃ c, IsInfinityColimit d c)
    {c : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ X} (hc : IsColimitDiagram c) {P x : X _⦋0⦌}
    (p : Edge P x) (hx : colimitConeApex c = x) :
    ∃ c' : simplicialJoin K (Δ[0] : SSet.{v}) ⟶ X, IsColimitDiagram c' ∧ colimitConeApex c' = P ∧
      ∀ k : K _⦋0⦌, ∃ (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X)
        (l : Edge ((simplicialJoinInl K Δ[0] ≫ c').app (op ⦋0⦌) k)
          ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) k))
        (t : Edge ((simplicialJoinInl K Δ[0] ≫ c').app (op ⦋0⦌) k) P)
        (b : Edge ((simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) k) x),
        IsPullbackSquare s ∧ IsSquareWithSides s l t b p := by
  subst hx
  let α : ((ihom (Δ[1] : SSet.{v})).obj X) _⦋0⦌ :=
    functionSpaceVertexEquiv _ X (SSet.yonedaEquiv.symm p.edge)
  have hαe : (arrowVertexEdge α).edge = p.edge := by
    rw [arrowVertexEdge_functionSpaceVertex, Equiv.apply_symm_apply]
  have hα₀ : (arrowEndpoint X 0).app (op ⦋0⦌) α = P := by
    rw [← (arrowVertexEdge α).src_eq, hαe, p.src_eq]
  have hα₁ : (arrowEndpoint X 1).app (op ⦋0⦌) α = colimitConeApex c := by
    rw [← (arrowVertexEdge α).tgt_eq, hαe, p.tgt_eq]
  obtain ⟨β, hβ, hβc, hβα, hβ'⟩ := exists_isCartesianTransformation_isColimitDiagram hU hColim hc
    (SSet.const α) (by rw [SSet.const_comp, hα₁, colimitConeApex_const])
  have hv : β.app (op ⦋0⦌) (simplicialRightConeVertex K) = α :=
    (SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[0]) β).symm.trans
      ((congrArg SSet.yonedaEquiv hβα).trans (SSet.yonedaEquiv_const _))
  have h₀ : (arrowEndpoint X 0).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) = P :=
    (congrArg _ hv).trans hα₀
  have h₁ : (arrowEndpoint X 1).app (op ⦋0⦌) (β.app (op ⦋0⦌) (simplicialRightConeVertex K)) =
      colimitConeApex c := (congrArg _ hv).trans hα₁
  refine ⟨β ≫ arrowEndpoint X 0, hβ',
    (SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[0]) _).trans h₀, fun k ↦ ?_⟩
  let F := (simplicialRightConeLeg k).map β
  have hF : SSet.yonedaEquiv.symm F.edge =
      SSet.yonedaEquiv.symm (simplicialRightConeLeg k).edge ≫ β :=
    (SSet.yonedaEquiv_symm_comp _ _).symm
  have hk : (arrowEndpoint X 1).app (op ⦋0⦌) (β.app (op ⦋0⦌)
      ((simplicialJoinInl K Δ[0]).app (op ⦋0⦌) k)) =
        (simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) k := by
    rw [← hβc]; rfl
  refine ⟨uncurry (SSet.yonedaEquiv.symm F.edge), (arrowVertexEdge _).ofEq rfl hk,
    (F.map (arrowEndpoint X 0)).ofEq rfl h₀, (F.map (arrowEndpoint X 1)).ofEq hk h₁, ?_,
    (isSquareWithSides_uncurry_edge F).of_edge_eq rfl rfl rfl (hv ▸ hαe).symm⟩
  rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hF]
  exact (isCartesianTransformation_iff_cartesianEdges β).1 hβ _

private theorem exists_edge_of_hom {X : SSet.{v}} [X.Quasicategory] {x y : X _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) : ∃ e : Edge x y, homMk e = φ :=
  LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom φ

section Closure

variable {B X : SSet.{max (u + 1) w}} [B.Quasicategory] [X.Quasicategory] {g : B ⟶ X}
  {κ : Cardinal.{w}}

/-- The pullback of two values of `g` over a `κ`-filtered colimit of values of `g`. -/
private theorem kappaFilteredColimitObjects_pullback_values (hC : AdmitsSmallColimits.{u} X)
    (hlim : AdmitsFiniteColimits X.op)
    (hL : ∀ (J : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      Nonempty (LeftExactColimit J X))
    (hg : SimplicialMap.IsFullyFaithful g)
    (hcompact : ∀ b : B _⦋0⦌, IsKappaCompactObject.{max (u + 1) w, w, u} κ (g.app (op ⦋0⦌) b))
    (hfin : IsStableUnderFiniteLimits (essentialImageProperty g)) {b b' : B _⦋0⦌} {s w : X _⦋0⦌}
    (hs : kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk s))
    {φ : HomotopyCategory.mk (g.app (op ⦋0⦌) b) ⟶ HomotopyCategory.mk s}
    {ψ : HomotopyCategory.mk (g.app (op ⦋0⦌) b') ⟶ HomotopyCategory.mk s}
    (h : IsPullbackObject φ ψ w) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk w) := by
  obtain ⟨K, _, hK, d, c, hd, hc, ⟨i⟩⟩ := hs
  obtain ⟨e, he⟩ := exists_edge_of_hom (φ ≫ i.inv)
  obtain ⟨f, hf⟩ := exists_edge_of_hom (ψ ≫ i.inv)
  obtain ⟨J, _, hJ, W, hW, hWa, hWb⟩ := (hcompact b).exists_colimitDiagram_pullback hlim hL hK c hc
    (hcompact b') (colimitConeApex_const c).symm e f
  have hval (z : B _⦋0⦌) : essentialImageProperty g (HomotopyCategory.mk (g.app (op ⦋0⦌) z)) :=
    ⟨HomotopyCategory.mk z, ⟨Iso.refl _⟩⟩
  have key := kappaFilteredColimitObjects_colimitConeApex_of_essentialImage hC hg hJ W hW fun j ↦ by
    obtain ⟨k, φ', ψ', hk⟩ := hWb j
    refine hfin.prop_of_isPullbackObject hk (hval b) (hval b') ?_
    rw [hd]
    exact hval _
  obtain ⟨m⟩ := IsPullbackObject.nonempty_iso hWa (he ▸ hf ▸ h.comp_isIso i.inv)
  exact kappaFilteredColimitObjects_of_iso m key

omit [B.Quasicategory] in
/-- If the pullbacks of all values of `g` along `y ⟶ s` are `κ`-filtered colimits of values of `g`,
then so are the pullbacks of all such colimits. -/
private theorem kappaFilteredColimitObjects_pullback_step
    (hU : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hC : AdmitsSmallColimits.{u} X)
    (hstable : IsStableUnderSmallColimits.{u} (kappaFilteredColimitObjects.{u} g κ))
    {y s : X _⦋0⦌} {ψ : HomotopyCategory.mk y ⟶ HomotopyCategory.mk s}
    (hy : ∀ (b : B _⦋0⦌) (φ : HomotopyCategory.mk (g.app (op ⦋0⦌) b) ⟶ HomotopyCategory.mk s)
      (w : X _⦋0⦌), IsPullbackObject φ ψ w →
        kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk w))
    {x w : X _⦋0⦌} (hx : kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk x))
    {φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk s} (h : IsPullbackObject φ ψ w) :
    kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk w) := by
  have hy' {z : X _⦋0⦌} {b : B _⦋0⦌} (hz : z = g.app (op ⦋0⦌) b)
      (φ : HomotopyCategory.mk z ⟶ HomotopyCategory.mk s) (w : X _⦋0⦌)
      (h : IsPullbackObject φ ψ w) :
      kappaFilteredColimitObjects.{u} g κ (HomotopyCategory.mk w) := by
    subst hz
    exact hy b φ w h
  obtain ⟨K, _, hK, d, c, hd, hc, ⟨i⟩⟩ := hx
  have h' := h.isIso_comp i.hom
  obtain ⟨s₀, wa, wb, ac, bc, hs₀, hsq, h₁, h₂⟩ := h'
  obtain ⟨c', hc', hc'w, hleg⟩ := hc.exists_colimitDiagram_pullback (hU K) (fun d ↦ by
    obtain ⟨q, hq, hqc⟩ := hC d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]) wa rfl
  rw [isStableUnderSmallColimits_iff] at hstable
  have key := hstable (K := K) c' hc' fun k ↦ by
    obtain ⟨t, l, t', b, ht, htq⟩ := hleg k
    obtain ⟨bot, hbot⟩ := exists_edge_of_hom (homMk b ≫ homMk ac)
    obtain ⟨r, top, hr, hrq⟩ := ht.exists_paste hs₀ htq hsq hbot.symm
    have hk : (simplicialJoinInl K Δ[0] ≫ c).app (op ⦋0⦌) k =
        g.app (op ⦋0⦌) (d.app (op ⦋0⦌) k) :=
      congrArg (fun p : K ⟶ X ↦ p.app (op ⦋0⦌) k) hd
    exact hy' hk _ _ (h₂ ▸ hr.isPullbackObject hrq)
  rw [← hc'w]
  exact key

/-- **Closure under finite limits.** Let `X` be an ∞-category with small colimits and finite limits
in which colimits are universal and `κ`-filtered colimits are left exact. Let `g : B ⟶ X` be a
fully faithful functor from a small ∞-category with values in the `κ`-compact objects, whose
essential image contains the colimits of all `κ`-small diagrams of its objects and is stable under
finite limits. Then the `κ`-filtered colimits of values of `g` are stable under finite limits. -/
theorem isStableUnderFiniteLimits_kappaFilteredColimitObjects [FunctorToTypes.Small.{u} B]
    (hC : AdmitsSmallColimits.{u} X) (hlim : AdmitsFiniteColimits X.op)
    (hU : HasSmallUniversalColimits.{max (u + 1) w, u} X)
    (hL : ∀ (J : SSet.{max (u + 1) w}) [FunctorToTypes.Small.{u} J], IsKappaFiltered J κ →
      Nonempty (LeftExactColimit J X))
    (hκ : κ.IsRegular) (hg : SimplicialMap.IsFullyFaithful g)
    (hcompact : ∀ b : B _⦋0⦌, IsKappaCompactObject.{max (u + 1) w, w, u} κ (g.app (op ⦋0⦌) b))
    (hsmall : ∀ ⦃V : SSet.{max (u + 1) w}⦄, LeanFormalizations.Quasicategories.IsKappaSmall V κ →
      ∀ c : simplicialRightCone V ⟶ X, IsColimitDiagram c →
        (∀ k : V _⦋0⦌, essentialImageProperty g (HomotopyCategory.mk
          ((simplicialRightConeDiagram.app V ≫ c).app (op ⦋0⦌) k))) →
        essentialImageProperty g (HomotopyCategory.mk (colimitConeApex c)))
    (hfin : IsStableUnderFiniteLimits (essentialImageProperty g)) :
    IsStableUnderFiniteLimits (kappaFilteredColimitObjects.{u} g κ) := by
  have : (kappaFilteredColimitObjects.{u} g κ).IsClosedUnderIsomorphisms :=
    ⟨fun e hx ↦ kappaFilteredColimitObjects_of_iso e hx⟩
  have hstable : IsStableUnderSmallColimits.{u} (kappaFilteredColimitObjects.{u} g κ) :=
    isStableUnderSmallColimits_kappaFilteredColimitObjects.{u, w, w} hC hκ hg hcompact hsmall
  refine isStableUnderFiniteLimits_of_isFinal_of_isPullbackObject hlim (fun x hx ↦ ?_) ?_
  · obtain ⟨b, ⟨i⟩⟩ := hfin.prop_of_isFinal hx
    exact kappaFilteredColimitObjects_of_iso i
      (kappaFilteredColimitObjects_apply hκ (HomotopyCategory.objEquiv b))
  · intro x y s w φ ψ h hx hy hs
    refine kappaFilteredColimitObjects_pullback_step hU hC hstable (fun b φ w h ↦ ?_) hx h
    refine kappaFilteredColimitObjects_pullback_step hU hC hstable (fun b' φ' w' h' ↦ ?_) hy h.symm
    exact kappaFilteredColimitObjects_pullback_values hC hlim hL hg hcompact hfin hs h'

end Closure

end

end HigherToposTheory
