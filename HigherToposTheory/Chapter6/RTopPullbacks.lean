module

public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter6.RTopPullbacks.CoherentNerve
public import HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction
public import HigherToposTheory.Chapter6.RTopPullbacks.PresheafFunctor
public import HigherToposTheory.Chapter6.RTopPullbacks.PresheafPullback
public import HigherToposTheory.Chapter6.RTopPullbacks.SmallRexClosure

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.GiraudFromDescent
import HigherToposTheory.Chapter6.GiraudTopos
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import HigherToposTheory.Chapter6.SmallColimitDescent
import all HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# Pullbacks in `RTop` (HTT Proposition 6.3.4.6)

This module proves [HTT Proposition 6.3.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=631)
(April 9, 2017, printed pp. 613–615): the ∞-category `RTop` of ∞-topoi and geometric morphisms
admits pullbacks (`admitsPullbacks_rTop`).

The prerequisites HTT Proposition 6.1.5.2, Proposition 6.1.5.3
(`GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization`, wrapped here as
`exists_finiteLimit_presheafGeometricMorphism`), and Proposition 6.2.1.2
(`PullbackStableSaturation.isSmallGeneratedStronglySaturated_pullbackStableClosure`, used in
`LocalizationReduction.lean` to make Observation (b) unconditional) are all proved on `main`.

The two still-unmerged prerequisites covered by open PRs are taken as explicit, precisely matched
checked hypotheses:

- `CatInfinityLexAdmitsSmallColimitsHypothesis` (HTT Lemma 6.3.4.4, open PR #2020 / Hub #3348):
  `Cat_∞^{lex}` admits small colimits.
- `GeometricPresheafFactorizationHypothesis` (HTT Lemma 6.3.4.5, open draft PR #1752): every
  geometric morphism `X ⟶ printedPresheaves C` (with `C` small admitting finite limits) factors up
  to homotopy as a fully faithful geometric morphism `X ⟶ printedPresheaves D` followed by presheaf
  restriction along a left exact functor `C ⟶ D` between small quasicategories admitting finite
  limits.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LeftExactInfinityCategories
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

namespace HigherToposTheory.RTopPullbacks

noncomputable section

/-- **HTT Proposition 6.1.5.3 (geometric morphism form)** (via
`GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization` and
`htt61319_of_isPresentable`): every ∞-topos `Z` admits a fully faithful geometric morphism into
`printedPresheaves C` for a small quasicategory `C` admitting finite limits
(`AdmitsFiniteColimits C.op`). -/
theorem exists_finiteLimit_presheafGeometricMorphism
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), AdmitsFiniteColimits C.op ∧
      ∃ (i : GeometricMorphism.{u, u + 1} Z (printedPresheaves C)),
        SimplicialMap.IsFullyFaithful i.pushforward := by
  let : Z.Quasicategory := hZ.quasicategory
  have hDesc : HasColimitDescent.{u, u + 1} Z :=
    fun K _ α hq hK ↦ IsInfinityTopos.isColimitDiagram_iff_isCartesianTransformation hZ hq hK
  obtain ⟨hPres, hUniv, hDisj, hEff⟩ :=
    htt61319_of_isPresentable (IsInfinityTopos.isPresentableQuasicategory hZ) hDesc
  have hInd : IsIndPresentableQuasicategory.{u, u + 1} Z :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory Z).1 hPres
  obtain ⟨C, hCq, hCfin, L, G, hAdj, hG, hLex, -⟩ :=
    GiraudPresheafPresentation.exists_finiteLimitPresheafLocalization.{u, u + 1}
      hInd hUniv hDisj hEff
  let : C.Quasicategory := hCq
  let e : PresheafAmbient.presheaves.{u, u + 1} C ≅ printedPresheaves C :=
    uliftFunctorSelfIso.{u + 1} (printedPresheaves C)
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  have heAdj : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_iso e.symm
  have heLex : IsLeftExact e.inv :=
    isLeftExact_of_categoricalEquivalences (categoricalEquivalences.of_isIso e.inv)
  have heFF : SimplicialMap.IsFullyFaithful e.hom :=
    categoricalEquivalences.fullyFaithful (categoricalEquivalences.of_isIso e.hom)
  let i : GeometricMorphism.{u, u + 1} Z (printedPresheaves C) :=
    { sourceTopos := hZ
      targetTopos := isInfinityTopos_printedPresheaves C
      pushforward := G ≫ e.hom
      inverseImage := e.inv ≫ L
      adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _ heAdj hAdj
      leftExact := isLeftExact_comp heLex hLex }
  exact ⟨C, hCq, hCfin, i, SimplicialMap.IsFullyFaithful.comp hG heFF⟩

/-- Explicit hypothesis for **HTT Lemma 6.3.4.4** (Hub #3348):
the ∞-category `Cat_∞^{lex}` of small ∞-categories admitting finite limits and left exact functors
admits small colimits. -/
abbrev CatInfinityLexAdmitsSmallColimitsHypothesis : Prop :=
  PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (catInfinityLex.{u} : SSet.{u + 1})

/-- Explicit hypothesis for **HTT Lemma 6.3.4.5** (covered by open draft PR #1752):
given a small quasicategory `C` admitting finite limits and a geometric morphism
`G : X ⟶ printedPresheaves C`, there exist a small quasicategory `D` admitting finite limits,
a left exact functor `g : C ⟶ D`, and a fully faithful geometric morphism
`i : X ⟶ printedPresheaves D` such that `i.pushforward ≫ covPresheafRestriction (opFunctor.map g)`
is homotopic to `G.pushforward`. -/
def GeometricPresheafFactorizationHypothesis : Prop :=
  ∀ {C : SSet.{u}} [C.Quasicategory], AdmitsFiniteColimits C.op →
    ∀ {X : SSet.{u + 1}} (G : GeometricMorphism.{u, u + 1} X (printedPresheaves C)),
      ∃ (D : SSet.{u}) (_ : D.Quasicategory), AdmitsFiniteColimits D.op ∧
        ∃ (g : C ⟶ D), IsLeftExact g ∧
          ∃ (i : GeometricMorphism.{u, u + 1} X (printedPresheaves D)),
            SimplicialMap.IsFullyFaithful i.pushforward ∧
            AreHomotopic (i.pushforward ≫ covPresheafRestriction (opFunctor.map g)) G.pushforward

/-- Every cospan `(g : X ⟶ Z, f : Y ⟶ Z)` of geometric morphisms admits a pullback square in
`rTop.{u}`, under the explicit hypotheses for HTT 6.3.4.4 and 6.3.4.5. -/
theorem exists_isPullbackSquare_rTop
    (h6344 : CatInfinityLexAdmitsSmallColimitsHypothesis.{u})
    (h6345 : GeometricPresheafFactorizationHypothesis.{u})
    {X Y Z : SSet.{u + 1}}
    (g : GeometricMorphism.{u, u + 1} X Z) (f : GeometricMorphism.{u, u + 1} Y Z) :
    ∃ (w : (rTop.{u} : SSet.{u + 2}) _⦋0⦌)
      (wx : Edge w (toposVertex g.sourceTopos))
      (wy : Edge w (toposVertex f.sourceTopos))
      (s : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (rTop.{u} : SSet.{u + 2})),
      IsPullbackSquare s ∧ IsSquareWithSides s wx wy (rTopSide g) (rTopSide f) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  -- Step 1 (HTT 6.1.5.3 + Observation (a)): reduce the target `Z` to `printedPresheaves C`.
  obtain ⟨C, hCq, hC, iZ, hiZ⟩ := exists_finiteLimit_presheafGeometricMorphism g.targetTopos
  let : C.Quasicategory := hCq
  refine exists_isPullbackSquare_rTop_of_target_localization g f iZ hiZ ?_
  -- Step 2 (HTT 6.3.4.5): factor `g ≫ iZ` and `f ≫ iZ` through presheaf categories.
  obtain ⟨D₁, hD₁q, hD₁, h₁, hh₁, iX, hiX, hHom₁⟩ := h6345 hC (g.comp iZ)
  obtain ⟨D₂, hD₂q, hD₂, h₂, hh₂, iY, hiY, hHom₂⟩ := h6345 hC (f.comp iZ)
  let : D₁.Quasicategory := hD₁q
  let : D₂.Quasicategory := hD₂q
  have hh₁' : IsRightExact (SSet.opFunctor.map h₁) :=
    (isKappaLeftExact_iff_op h₁ Cardinal.aleph0).1 hh₁
  have hh₂' : IsRightExact (SSet.opFunctor.map h₂) :=
    (isKappaLeftExact_iff_op h₂ Cardinal.aleph0).1 hh₂
  let : C.op.Quasicategory := hh₁'.1
  let : D₁.op.Quasicategory := hh₁'.2.1
  let : D₂.op.Quasicategory := hh₂'.2.1
  let r₁ : GeometricMorphism.{u, u + 1} (printedPresheaves D₁) (printedPresheaves C) :=
    covPresheafRestrictionGeometricMorphism hC hh₁'
  let r₂ : GeometricMorphism.{u, u + 1} (printedPresheaves D₂) (printedPresheaves C) :=
    covPresheafRestrictionGeometricMorphism hC hh₂'
  -- Step 3 (HTT 6.3.4.4): form the pullback of the presheaf restriction cospan `(r₁, r₂)`.
  have hPresheaf :=
    exists_isPullbackSquare_covPresheafRestriction h6344 hC hD₁ hD₂
      (SSet.opFunctor.map h₁) hh₁' (SSet.opFunctor.map h₂) hh₂'
  -- Step 4 (Observation (b), unconditional via HTT 6.2.1.2): restrict along `iX` and `iY`.
  have hLoc :=
    exists_isPullbackSquare_rTop_of_source_localizations iX hiX iY hiY r₁ r₂ hPresheaf
  -- Step 5: transport along the homotopy factorizations `iX ≫ r₁ ≃ g ≫ iZ`, `iY ≫ r₂ ≃ f ≫ iZ`.
  have hEqX : homMk (rTopSide (iX.comp r₁)) = homMk (rTopSide (g.comp iZ)) :=
    (homMk_rTopSide_comp iX r₁ (iX.comp r₁) (AreHomotopic.refl _)).symm.trans
      (homMk_rTopSide_comp iX r₁ (g.comp iZ) hHom₁)
  have hEqY : homMk (rTopSide (iY.comp r₂)) = homMk (rTopSide (f.comp iZ)) :=
    (homMk_rTopSide_comp iY r₂ (iY.comp r₂) (AreHomotopic.refl _)).symm.trans
      (homMk_rTopSide_comp iY r₂ (f.comp iZ) hHom₂)
  exact exists_isPullbackSquare_of_homMk_eq hEqX hEqY hLoc

/-- **HTT Proposition 6.3.4.6 (conditional on HTT Lemmas 6.3.4.4 and 6.3.4.5).** The ∞-category
`RTop` of ∞-topoi admits pullbacks, under the explicit checked hypotheses for HTT 6.3.4.4 and
6.3.4.5. -/
theorem admitsPullbacks_rTop
    (h6344 : CatInfinityLexAdmitsSmallColimitsHypothesis.{u})
    (h6345 : GeometricPresheafFactorizationHypothesis.{u}) :
    AdmitsPullbacks (rTop.{u} : SSet.{u + 2}) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  refine admitsPullbacks_of_forall_exists_isPullbackSquare fun {a b c} ac bc ↦ ?_
  obtain ⟨X, hX, rfl⟩ := exists_eq_toposVertex_rTop a
  obtain ⟨Y, hY, rfl⟩ := exists_eq_toposVertex_rTop b
  obtain ⟨Z, hZ, rfl⟩ := exists_eq_toposVertex_rTop c
  obtain ⟨g, rfl⟩ := exists_geometricMorphism_of_rTop_edge ac
  obtain ⟨f, rfl⟩ := exists_geometricMorphism_of_rTop_edge bc
  exact exists_isPullbackSquare_rTop h6344 h6345 g f

end

end HigherToposTheory.RTopPullbacks
