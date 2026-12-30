module

public import HigherToposTheory.Chapter6.NTopoi
public import HigherToposTheory.Chapter6.SmallUniversalColimits

import HigherToposTheory.Chapter6.CartesianTransformations
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectivityBaseChange
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import all HigherToposTheory.Chapter6.TruncatedSubcategoryLocalMorphisms
import all HigherToposTheory.Chapter6.UniversalColimitsLocalization

/-!
# Universal colimits in an `n`-topos

[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669)
(April 9, 2017, printed pp. 651–652):

> Let `𝒳` be an `n`-topos, `0 ≤ n ≤ ∞`. Then colimits in `𝒳` are universal.

As in the source, Lemma 6.1.3.15 reduces the claim to the truncated presheaves
`τ≤n-1 𝒫(C)`. The source then reduces further to spaces and uses Proposition 5.5.6.28, the
compatibility of truncation with the pullback functors. We do not take either step. Instead we
prove, for every `∞`-topos `𝒴` and every `m ≥ -2`, that colimits in `τ≤m 𝒴` are universal.

Let `α` be a Cartesian transformation of cones in `τ≤m 𝒴` whose target `q` is a colimit cone.
Compare `q` with a colimit cone `q₀` in `𝒴` of the same diagram. The map from the cone point of
`q₀` to the cone point of `q` is `(m + 1)`-connective, because `q` is a colimit cone in `τ≤m 𝒴`.
Extend `α` to a Cartesian transformation lying over this comparison. Its source at `q₀` is a
colimit cone in `𝒴`, because colimits in `𝒴` are universal. The map between the two source cone
points is a pullback of the comparison of target cone points, so it is `(m + 1)`-connective
(HTT Proposition 6.5.1.16). Hence the source of `α` is a colimit cone in `τ≤m 𝒴`.

## Main results

- `IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects`: colimits in `τ≤m 𝒴` are
  universal.
- `IsNTopos.hasSmallUniversalColimits`: HTT Proposition 6.4.4.6 for finite `n`. For `n = ∞` an
  `n`-topos is an `∞`-topos, and the statement is
  `IsInfinityTopos.hasSmallUniversalColimits_anyUniverse` (HTT Proposition 6.1.3.10(1)).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open TruncatedSubcategoryLocalMorphisms in
/-- In an `∞`-topos, the source edge of a Cartesian edge of `Fun(Δ¹, 𝒴)` is `n`-connective if its
target edge is. -/
private theorem isNConnective_source_of_isCartesianEdge {Y : SSet.{u + 1}}
    (hY : IsInfinityTopos.{u, u + 1} Y)
    (s : (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y)
    (hs : IsCartesianEdge (arrowEndpoint Y 1) s) (n : WithBot (WithTop ℕ))
    (h : IsNConnective n (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1)))) :
    IsNConnective n (Edge.mk' (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0))) := by
  let : Y.Quasicategory := hY.connectivityAmbient.quasicategory
  have hPb : IsPullbackSquare (uncurry s) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare s).1 hs
  let e₀ : Edge
      ((arrowEndpoint Y 0).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint Y 0).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    Edge.mk (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
  let e₁ : Edge
      ((arrowEndpoint Y 1).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      ((arrowEndpoint Y 1).app (op ⦋0⦌) (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :=
    Edge.mk (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp,
        yonedaEquiv_δ_comp_eq_app]; rfl)
  have hSq : IsSquareWithSides (uncurry s)
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
      e₀ e₁
      (arrowVertexEdge (s.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) := by
    constructor
    · rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      exact (lift_const_comp_uncurry s _).symm
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 0)) = _
      rw [Equiv.symm_apply_apply]
      change (s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Y) = _
      rw [comp_evalAtVertex]
    · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s ≫ arrowEndpoint Y 1)) = _
      rw [Equiv.symm_apply_apply]
      change (s ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Y) = _
      rw [comp_evalAtVertex]
    · rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      exact (lift_const_comp_uncurry s _).symm
  have h₁ : IsNConnective n e₁ :=
    (isNConnective_iff_of_edge_eq (f' := e₁) (Edge.mk'_edge _) n).1 h
  have h₀ : IsNConnective n e₀ :=
    hY.connectivityAmbient.isNConnective_of_isPullbackSquare
      ((isPullbackSquare_swap _).2 hPb) hSq.swap h₁
  exact (isNConnective_iff_of_edge_eq (f := e₀) (Edge.mk'_edge _).symm n).1 h₀

open TruncatedSubcategoryLocalMorphisms in
/-- **Universal colimits in `τ≤m 𝒴`.** Let `𝒴` be an `∞`-topos and `m ≥ -2`. Then colimits of
`u`-small shape in the full subcategory `τ≤m 𝒴` of `m`-truncated objects are universal. This is
the case `𝒳 = τ≤m 𝒴` of
[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669). -/
theorem IsInfinityTopos.hasSmallUniversalColimits_truncatedObjects {Y : SSet.{u + 1}}
    [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) {m : ℤ} (hm : -2 ≤ m) :
    let : (truncatedObjects m Y : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
    HasSmallUniversalColimits.{u + 1, u} (truncatedObjects m Y : SSet.{u + 1}) := by
  let X := (truncatedObjects m Y : SSet.{u + 1})
  let ι := (truncatedObjects m Y).ι
  let : X.Quasicategory := fullSubcategory_quasicategory _
  intro _ K _
  obtain ⟨L, hAdj⟩ := hY.isReflectiveSubcategory_truncated hm
  have hXcart : IsCartesianFibration (arrowEndpoint X 1) :=
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op
      (admitsFiniteColimits_op_truncatedObjects hY.admitsFiniteColimits_op m)
  have hYuniv : HasUniversalColimitsOfShape K Y := isInfinityTopos_hasSmallUniversalColimits hY K
  have hYcart : IsCartesianFibration (arrowEndpoint Y 1) := hYuniv.1
  have hConeY (d : K ⟶ Y) :
      ∃ q : simplicialRightCone K ⟶ Y, simplicialJoinInl K Δ[0] ≫ q = d ∧ IsColimitDiagram q :=
    hY.admitsSmallColimits d
  have hColimY (d : K ⟶ Y) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hc⟩ := hConeY d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  have hColimX (d : K ⟶ X) : ∃ c, IsInfinityColimit d c := by
    obtain ⟨q, hq, hc⟩ := admitsColimitsOfShape_truncatedObjects hY hm d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hXcart hColimX).2 ?_
  intro α hα hq
  let ιArr := (ihom (Δ[1] : SSet.{u + 1})).map ι
  let αY := α ≫ ιArr
  let q := α ≫ arrowEndpoint X 1
  let p := α ≫ arrowEndpoint X 0
  have hαY : IsCartesianTransformation αY :=
    hα.postcomp_of_preservesPullbacks fun c hc ↦ hAdj.isLimitDiagram_comp c hc
  -- Compare `q` with a colimit cone `q₀` in `𝒴` of the same diagram.
  obtain ⟨q₀, hq₀base, hq₀⟩ := hConeY (simplicialJoinInl K Δ[0] ≫ (q ≫ ι))
  obtain ⟨Q, hQ₀, hQ₁⟩ := exists_joinInterval_of_isColimitDiagram q₀ (q ≫ ι) hq₀base rfl hq₀
  have hQbase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ Q =
      (simplicialJoinInl K Δ[0] ≫ q) ≫ ι := by
    rw [← joinIntervalConeInclusion_base K 1, Category.assoc, hQ₁, Category.assoc]
    rfl
  have hQconn : IsNConnective (connectivityDegreeOfInt (m + 1))
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q))) :=
    (isColimitDiagram_truncatedObjects_iff_isNConnective hY hm (d := simplicialJoinInl K Δ[0] ≫ q)
      (c := q₀) (hq₀base.trans (by simp only [q, Category.assoc]; rfl)) hq₀ (c₀ := q) rfl Q hQbase hQ₀ hQ₁).1 hq
  -- Extend `αY` to a Cartesian transformation over `Q`.
  have hTarget : αY ≫ arrowEndpoint Y 1 = q ≫ ι := by
    simp only [αY, q, ιArr, Category.assoc]
    rw [arrowEndpoint_postcomp]
  obtain ⟨Θ, hΘ₁, hΘtarget, hΘ⟩ :=
    exists_cartesianTransformation_joinInterval hYcart αY hαY Q (hQ₁.trans hTarget.symm)
  let P := Θ ≫ arrowEndpoint Y 0
  -- Its source at `q₀` is a colimit cone in `𝒴`.
  have hΘ₀cart : IsCartesianTransformation (joinIntervalConeInclusion K 0 ≫ Θ) := fun e ↦ by
    rw [← Category.assoc]
    exact hΘ _
  have hΘ₀ : IsColimitDiagram ((joinIntervalConeInclusion K 0 ≫ Θ) ≫ arrowEndpoint Y 1) := by
    rwa [Category.assoc, hΘtarget, hQ₀]
  have hP₀ : IsColimitDiagram (joinIntervalConeInclusion K 0 ≫ P) := by
    have h := (hasUniversalColimitsOfShape_iff_cartesianTransformation hYcart hColimY).1 hYuniv _
      hΘ₀cart hΘ₀
    rwa [Category.assoc] at h
  -- The comparison of source cone points is `(m + 1)`-connective.
  have hPconn : IsNConnective (connectivityDegreeOfInt (m + 1))
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ P))) := by
    let a := simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Θ
    have ha : IsCartesianEdge (arrowEndpoint Y 1) a :=
      (isCartesianTransformation_iff_cartesianEdges Θ).1 hΘ (simplicialJoinInr K Δ[1])
    have e₁ : a ≫ arrowEndpoint Y 1 = simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ Q := by
      simp only [a, Category.assoc, hΘtarget]
    have e₀ : a ≫ arrowEndpoint Y 0 = simplicialJoinInr K (Δ[1] : SSet.{u + 1}) ≫ P := by
      simp only [a, P, Category.assoc]
    have h := isNConnective_source_of_isCartesianEdge hY a ha _ (by rw [e₁]; exact hQconn)
    rw [e₀] at h
    exact h
  have hP₁ : joinIntervalConeInclusion K 1 ≫ P = p ≫ ι := by
    have hΘ₁' : joinIntervalConeInclusion K 1 ≫ Θ = αY := hΘ₁
    dsimp only [P, p]
    rw [← Category.assoc, hΘ₁']
    simp only [αY, ιArr, Category.assoc]
    rw [LeanFormalizations.Quasicategories.arrowEndpoint_postcomp 0 ι]
  have hPbase : simplicialJoinInl K (Δ[1] : SSet.{u + 1}) ≫ P =
      (simplicialJoinInl K Δ[0] ≫ p) ≫ ι := by
    rw [← joinIntervalConeInclusion_base K 1, Category.assoc, hP₁]
    simp only [Category.assoc]
  have hcBase : simplicialJoinInl K Δ[0] ≫ (joinIntervalConeInclusion K 0 ≫ P) =
      (simplicialJoinInl K Δ[0] ≫ p) ≫ ι := by
    rw [← Category.assoc, joinIntervalConeInclusion_base K 0]
    exact hPbase
  exact (isColimitDiagram_truncatedObjects_iff_isNConnective hY hm
    (d := simplicialJoinInl K Δ[0] ≫ p) (c := joinIntervalConeInclusion K 0 ≫ P)
    hcBase hP₀ (c₀ := p) rfl
    P hPbase rfl hP₁).2 hPconn

open TruncatedSubcategoryLocalMorphisms in
/-- **[HTT Proposition 6.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=669), finite
`n`.** Colimits in an `n`-topos are universal: pullback functors preserve colimits of `u`-small
shape. Here the `n`-topos lives in the ambient universe `u + 1`. For `n = ∞` see
`IsInfinityTopos.hasSmallUniversalColimits_anyUniverse`. -/
theorem IsNTopos.hasSmallUniversalColimits {n : ℕ} {X : SSet.{u + 1}}
    (hX : IsNTopos.{u, u + 1} n X) : HasSmallUniversalColimits.{u + 1, u} X := by
  have : X.Quasicategory := hX.quasicategory
  obtain ⟨C, hC, L, R, hAdj, hR, hL, -⟩ := hX
  let P := PresheafAmbient.presheaves.{u, u + 1} C
  have hP : IsInfinityTopos.{u, u + 1} P := InfinityToposIsSemitopos.isInfinityTopos_presheaves C
  let : P.Quasicategory := hP.quasicategory
  have hm : -2 ≤ (n : ℤ) - 1 := by omega
  let : (truncatedObjects ((n : ℤ) - 1) P : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine hAdj.hasUniversalColimits_smallShapes_of_leftExact hR hL (fun K _ d ↦ ?_)
    (hP.hasSmallUniversalColimits_truncatedObjects hm)
  obtain ⟨q, hq, hc⟩ := admitsColimitsOfShape_truncatedObjects hP hm d
  refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

end

end HigherToposTheory
