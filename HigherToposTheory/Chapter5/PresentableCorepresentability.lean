module

public import HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
public import HigherToposTheory.Chapter4.CorepresentableLeftFibrations
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter6.SlicePresentability

import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter5.PresentableCorepresentability.RankSuppliers
import all HigherToposTheory.Chapter5.PresentableCorepresentability.EventualCompact
import all HigherToposTheory.Chapter5.PresentableCorepresentability.SmallCompactTotal
import all HigherToposTheory.Chapter5.PresentableCorepresentability.IdentityCone
import all HigherToposTheory.Chapter5.PresentableCorepresentability.ConeIdempotent
import all HigherToposTheory.Chapter5.PresentableCorepresentability.CompactIdemSplit
import all HigherToposTheory.Chapter5.PresentableCorepresentability.OriginalConeSplit
import all HigherToposTheory.Chapter5.PresentableCorepresentability.PointLocalization

/-!
# Corepresentability on presentable quasicategories

[HTT Proposition 5.5.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=483)
(April 2017, pp. 465–466). The proof forms the actual compact restriction
of the given left fibration and lifts a limiting cone on a small model.
The self-leg of the resulting cone on the identity gives a coherent
idempotent. Its split point corepresents the original functor by compact
generation and the covariant equivalence criterion.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

/-- The literal classifying left fibration has an initial vertex exactly
when the original presentable functor is accessible and preserves small limits. -/
theorem initial_classifier_iff {C E : SSet.{u+1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u,u+1} C)
    {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F))) :
    (∃ x : E _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial E x) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u+1,u,u} F κ) ∧
        (∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
          (q : simplicialLeftCone K ⟶ C), IsLimitDiagram q → IsLimitDiagram (q ≫ F)) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨κ, hκ⟩ := eventualCompact_of_presentable hC (p.app (op ⦋0⦌) x)
    exact ⟨⟨κ, isSmallKappaContinuous_of_initial_classifier hp hF hx hκ⟩,
      fun q hq ↦ isLimitDiagram_comp_of_initial_classifier hp hF hx q hq⟩
  · rintro ⟨⟨κ, hκ⟩, hpres⟩
    obtain ⟨τ, hlt, hτ, hCol, hSmallBase, hGen⟩ := exists_commonRank hC hκ.domain.isRegular
    have hτ₀ : Cardinal.aleph0 < τ := hκ.domain.isRegular.aleph0_le.trans_lt hlt
    have hτF : IsSmallKappaContinuous.{u+1,u,u} F τ := ⟨hCol, hκ.codomain,
      fun hK c hc ↦ hκ.preserves_colimit (hK.of_le hκ.domain.isRegular hlt.le) c hc⟩
    let A := presentableCompactSubcategory C τ
    let T := presentableCompactSlice p τ
    let σ := pullback.snd p A.ι
    let t := pullback.fst p A.ι
    let : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
    have hσ : leftFibrations σ :=
      leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
    let : T.Quasicategory := leftFibrationTotal_quasicategory hσ
    obtain ⟨J, hSmallJ, _, j, hj⟩ := essentiallySmall_compactSlice hp hF hSmallBase
    let : FunctorToTypes.Small.{u} J := hSmallJ
    obtain ⟨q, hq, hlim⟩ := exists_original_smallLimit hC ((j ≫ t) ≫ p)
    obtain ⟨r, hr⟩ := exists_leftCone_lift_to_presentableCompactSlice hp hF hτF hGen j q hq
      (hpres q hlim)
    obtain ⟨s, hs, _⟩ := exists_identityCone_of_categoricalEquivalence j hj r hr
    let d := coherentIdempotentOfIdentityCone s hs
    obtain ⟨ψ, hψ⟩ := exists_split_idempotent_in_compactSlice hp hC hτ hτ₀ d
    have hPoint := pointIso_of_split_identityCone σ s hs ψ hψ
    let a := nervePointOver ψ WalkingRetract.Y
    let x := SSet.yonedaEquiv a
    have ha : (SSet.const x : (Δ[0] : SSet.{u+1}) ⟶ T) = a := by
      apply SSet.yonedaEquiv.injective
      exact SSet.yonedaEquiv_const x
    have hx : covariantHEquivalences A.toSSet (corepresentingPointInclusion σ x) := by
      change W A.toSSet (overCompose (SSet.const x) σ)
      rw [ha]
      exact hPoint
    have hdetect := detectsCorepresentingPointsOnCompactSlice hp hF hτF hGen
    exact ⟨t.app (op ⦋0⦌) x,
      (isInitial_iff_covariantHEquivalences_corepresentingPoint hp _).2 (hdetect x hx)⟩

/-- **HTT Proposition 5.5.2.7.** In the original left fibration
classifying a functor on a presentable quasicategory, a corepresenting
point exists precisely when the functor is accessible and preserves
small limits. The criterion uses the original mapping-space map
at every vertex. -/
theorem corepresentable_iff_accessible_and_preservesSmallLimits
    {C E : SSet.{u+1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u,u+1} C)
    {p : E ⟶ C} (hp : leftFibrations p) {F : C ⟶ spaces.{u}}
    (f : Over.mk p ⟶ leftFibrationClassifierPullback F)
    (hf : SimplicialMap.IsCategoricalEquivalence f.left) :
    (∃ x : E _⦋0⦌, ∀ s : C _⦋0⦌,
        IsIso (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap x f s))) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u+1,u,u} F κ) ∧
        (∀ {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K]
          (q : simplicialLeftCone K ⟶ C), IsLimitDiagram q → IsLimitDiagram (q ≫ F)) := by
  have hfp : leftFibrations (leftFibrationClassifierPullback F).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  have hfCov := covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence f hf.categoricalEquivalences
  have hZ : LeftFibrationCovariantZigzag (Over.mk p) (leftFibrationClassifierPullback F) :=
    Relation.EqvGen.rel _ _ ⟨hp, hfp, f, hfCov⟩
  let : E.Quasicategory := leftFibrationTotal_quasicategory hp
  have hx (x : E _⦋0⦌) :
      (∀ s : C _⦋0⦌, IsIso
        (toKanHomotopyCategory.map (leftFibrationClassifierCorepresentingMap x f s))) ↔
        LeanFormalizations.Quasicategories.IsInitial E x :=
    ((corepresentableLeftFibration_tfae_of_categoricalEquivalence p hp x F f hf).out 1 2).trans
      (SimplicialMap.isHInitial_iff_isInitial x)
  exact (exists_congr hx).trans (initial_classifier_iff hC hp hZ)

end
end HigherToposTheory.PresentableCorepresentability
