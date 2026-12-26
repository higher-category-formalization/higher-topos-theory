module

public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter6.RelativelyCompactFilteredApex
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.SlicePresentability
import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent

import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.FixedRankSpanPresentation
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactnessBridge
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutFromSmallSpan
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanCompactClosure
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.TestMapPullback
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSourcePushout
import HigherToposTheory.Chapter6.UniversalColimits

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u v w

public noncomputable section

namespace HigherToposTheory

/-- The vertex in the actual square with coordinates i and j. -/
@[expose] def cartesianPushoutVertex (i j : Fin 2) : ((Δ[1] : SSet.{u}) ⊗ Δ[1]) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The original edge of an arrow-valued square at the given vertex. -/
@[expose] def cartesianPushoutComponent {X : SSet.{u}}
    (α : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj X) (i j : Fin 2) :
    (Δ[1] : SSet.{u}) ⟶ X :=
  arrowVertexEquiv X (α.app (op ⦋0⦌) (cartesianPushoutVertex i j))

open RelativeCompactCartesianPushout

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **HTT Lemma 6.1.6.6.** In a presentable infinity-category with universal small colimits,
suppose it is accessible at a regular rank smaller than the specified regular compactness rank,
and the objects compact at that rank are stable under pullbacks. For a Cartesian
transformation of the two actual pushout squares, relative compactness of its
three span components implies relative compactness of its fourth component. -/
theorem isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] {κ τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hPres : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,v,w} X κ)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} X)
    (hPullback : ∀ P : (Δ[1] : SSet.{max (u+1) w}) ⊗ Δ[1] ⟶ X, IsPullbackSquare P →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 1 0)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 0 1)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 1 1)) →
      IsKappaCompactObject.{max (u+1) w,v,u} τ (P.app (op ⦋0⦌) (cartesianPushoutVertex 0 0)))
    (α : (Δ[1] : SSet.{max (u+1) w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{max (u+1) w})).obj X)
    (hα : IsCartesianTransformation α)
    (hσ : IsPushoutSquare (α ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (α ≫ arrowEndpoint X 1))
    (h00 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 0))
    (h10 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 0))
    (h01 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 1)) :
    IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 1) := by
  have hClose : CompactSmallColimitsClosed.{max (u+1) w,v,u} X τ := by
    intro J hJ hSmall c hc hSt
    exact @compactSmallColimitsClosed_of_admitsSmallColimits.{max (u+1) w,v,u}
      X inferInstance τ hτ hPres.2 J hJ hSmall c hc hSt
  let : FunctorToTypes.Small.{u} (SpanShape.{max (u + 1) w}) := small_spanShape
  exact relativelyCompact_fourth_of_smallCompactSpanPresentation hτ hPres.2
    (hU (SpanShape.{max (u + 1) w})) hClose
    (compactPushoutClosed_of_compactSmallColimitsClosed hτ hClose) hPullback
    α hα hσ.2 h00 h10 h01
    (hasSmallCompactSpanPresentation_of_accessible hκ hτ hκτ.le hPres.2 hAcc _)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- **HTT Lemma 6.1.6.6 at every rank above an accessibility rank.** In a presentable
∞-category with universal small colimits that is `κ`-accessible, let `τ ≥ κ` be regular. For a
Cartesian transformation of two pushout squares, relative `τ`-compactness of the three span
components implies relative `τ`-compactness of the fourth. Unlike the printed proof, this does not
assume that `τ`-compact objects are stable under pullbacks: a test map from a `τ`-compact object
is pulled back to a pushout square, which is approximated by `τ`-compact pushout squares, and the
test object is a retract of one of the stages. -/
theorem isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares_of_le
    {X : SSet.{max (u + 1) w}} [X.Quasicategory] {κ τ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ ≤ τ)
    (hPres : IsPresentableQuasicategory.{u, max (u + 1) w} X)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,v,w} X κ)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} X)
    (α : (Δ[1] : SSet.{max (u+1) w}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{max (u+1) w})).obj X)
    (hα : IsCartesianTransformation α)
    (hσ : IsPushoutSquare (α ≫ arrowEndpoint X 0) ∧ IsPushoutSquare (α ≫ arrowEndpoint X 1))
    (h00 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 0))
    (h10 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 0))
    (h01 : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 0 1)) :
    IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α 1 1) := by
  have hClose : CompactSmallColimitsClosed.{max (u+1) w,v,u} X τ := by
    intro J hJ hSmall c hc hSt
    exact @compactSmallColimitsClosed_of_admitsSmallColimits.{max (u+1) w,v,u}
      X inferInstance τ hτ hPres.2 J hJ hSmall c hc hSt
  have hPushout := compactPushoutClosed_of_compactSmallColimitsClosed hτ hClose
  let : FunctorToTypes.Small.{u} (SpanShape.{max (u + 1) w}) := small_spanShape
  have hUS := hU (SpanShape.{max (u + 1) w})
  have hp := hUS.1
  have hColimS (f : SpanShape.{max (u + 1) w} ⟶ X) : ∃ c, IsInfinityColimit f c := by
    obtain ⟨c, hb, hc⟩ := hPres.2 f
    exact ⟨(simplicialUndercategoryVertexEquiv f).symm ⟨c, hb⟩, by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc⟩
  let e := horn20RightConeIsoSquare.{max (u + 1) w}
  let aS := SSet.yonedaEquiv (simplicialRightConePoint.app (SpanShape.{max (u + 1) w}))
  have hae : e.hom.app (op ⦋0⦌) aS = squareVertex 1 1 := by
    have h := congrArg SSet.yonedaEquiv squarePoint_apex.{max (u + 1) w}
    rw [SSet.yonedaEquiv_comp] at h
    exact h
  have hinv (v : Square.{max (u + 1) w} _⦋0⦌) : e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) v) = v := by
    change (e.inv ≫ e.hom).app (op ⦋0⦌) v = v
    rw [Iso.inv_hom_id]; rfl
  have hinv' : e.inv.app (op ⦋0⦌) (squareVertex 1 1) = aS := by
    rw [← hae]
    change (e.hom ≫ e.inv).app (op ⦋0⦌) aS = aS
    rw [Iso.hom_inv_id]; rfl
  let r := e.hom ≫ α
  have hr : IsCartesianTransformation r := fun f ↦ by
    rw [← Category.assoc]
    exact hα _
  have hApex : cartesianPushoutComponent α 1 1 = arrowVertexEquiv X (r.app (op ⦋0⦌) aS) := by
    change _ = arrowVertexEquiv X (α.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) aS))
    rw [hae]; rfl
  rw [hApex]
  refine isRelativelyKappaCompact_apex_of_testPullbacks hp r hr ?_
  intro βZ γ hβZ hγ hγt hβZt hC hTgt
  let αZ := e.inv ≫ βZ
  have hαZ : IsCartesianTransformation αZ := fun f ↦ by
    rw [← Category.assoc]
    exact hβZ _
  have hσZ : IsPushoutSquare (αZ ≫ arrowEndpoint X 1) := by
    change IsColimitDiagram (e.hom ≫ e.inv ≫ βZ ≫ arrowEndpoint X 1)
    rw [Iso.hom_inv_id_assoc, hβZt]
    refine (hasUniversalColimitsOfShape_iff_cartesianTransformation hp hColimS).1 hUS γ hγ ?_
    rw [hγt]
    change IsColimitDiagram ((e.hom ≫ α) ≫ arrowEndpoint X 1)
    rw [Category.assoc]
    exact hσ.2
  have hComp (i j : Fin 2)
      (hij : IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (cartesianPushoutComponent α i j)) :
      IsRelativelyKappaCompact.{max (u+1) w,v,u} τ (arrowAt αZ (squareVertex i j)) := by
    have hm := hC (Set.ofPred fun f ↦ IsRelativelyKappaCompact.{max (u+1) w,v,u} τ f)
      (isPullbackStableArrowClass_isRelativelyKappaCompact τ)
      (e.inv.app (op ⦋0⦌) (squareVertex i j))
      (by
        change IsRelativelyKappaCompact.{max (u+1) w,v,u} τ
          (arrowVertexEquiv X (α.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _))))
        rw [hinv]
        exact hij)
    exact hm
  have hTip : IsKappaCompactObject.{max (u+1) w,v,u} τ
      ((αZ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (squareVertex 1 1)) := by
    change IsKappaCompactObject.{max (u+1) w,v,u} τ
      ((βZ ≫ arrowEndpoint X 1).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (squareVertex 1 1)))
    rw [hinv']
    exact hTgt
  have h := compactSource_fourth_of_compactPushoutApproximation hUS hColimS hPushout αZ hαZ
    (hComp 0 0 h00) (hComp 1 0 h10) (hComp 0 1 h01) hTip
    (compactPushout_of_smallCompactSpanPresentation hτ hPres.2 hClose hPushout
      (αZ ≫ arrowEndpoint X 1) hσZ
      (hasSmallCompactSpanPresentation_of_accessible hκ hτ hκτ hPres.2 hAcc _))
  change IsKappaCompactObject.{max (u+1) w,v,u} τ
      ((βZ ≫ arrowEndpoint X 0).app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) (squareVertex 1 1))) at h
  rwa [hinv'] at h

end HigherToposTheory
