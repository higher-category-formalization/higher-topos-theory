module

public import HigherToposTheory.Chapter5.PostnikovTowerLimits
public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.TwoTipConeChart
import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
# Convergent Postnikov towers are limit diagrams

This module proves
[HTT Remark 5.5.6.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
(April 9, 2017, printed p. 499): if Postnikov towers in `X` are convergent
(HTT Definition 5.5.6.23), then every Postnikov tower in `X` is a limit diagram. A tower
`F : N(ℤ_{≥ 0}^∞)^op ⟶ X` is read as the cone `towerConeChart ≫ F` on `N(ℤ_{≥ 0})^op` with
cone point `F(∞)`.

As in the Book's HTT Lemma 7.2.1.11, we assume that the truncation subcategories `τ≤n X` are
reflective. Presentability implies this by HTT Proposition 5.5.6.18, which the Book proves for
∞-topoi.

## Main results

* `isFullyFaithful_restriction_of_hasConvergentPostnikovTowers`: when Postnikov towers converge,
  restricting Postnikov towers to `N(ℤ_{≥ 0})^op` is fully faithful.
* `isLimitDiagram_of_hasConvergentPostnikovTowers`: HTT Remark 5.5.6.25, assuming that each
  `τ≤n X` is reflective.
* `isLimitDiagram_of_isInfinityTopos_of_hasConvergentPostnikovTowers`: the remark for an
  ∞-topos, where the reflectivity hypothesis holds.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.PostnikovTowers

/-- The base of the cone chart `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ≅ N(ℤ_{≥ 0}^∞)^op` is the inclusion
`N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op`. -/
theorem simplicialLeftConeDiagram_comp_towerConeChart :
    simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerConeChart.{u} =
      pretowerIndexIncl.{u} := by
  rw [towerConeChart, EndpointChain.topFlagLeftConeChart_base]
  rfl

/-- If Postnikov towers in `X` converge, then restricting Postnikov towers along
`N(ℤ_{≥ 0})^op ↪ N(ℤ_{≥ 0}^∞)^op` is fully faithful. -/
theorem isFullyFaithful_restriction_of_hasConvergentPostnikovTowers {X : SSet.{u}}
    [X.Quasicategory] (hConv : HasConvergentPostnikovTowers X) :
    SimplicialMap.IsFullyFaithful ((postnikovTowers X).ι ≫ towerRestriction X) := by
  rw [← postnikovTowerForget_ι]
  exact SimplicialMap.IsFullyFaithful.comp ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hConv)).1
    (isFullyFaithful_fullSubcategory_ι _)

/-- **HTT Remark 5.5.6.25, under a reflectivity hypothesis.** Let `X` be an ∞-category whose
truncation subcategories `τ≤n X` are reflective, as they are for presentable `X` by
HTT Proposition 5.5.6.18. If Postnikov towers in `X` are convergent, then every Postnikov tower
in `X` is a limit diagram. -/
theorem isLimitDiagram_of_hasConvergentPostnikovTowers {X : SSet.{u}} [X.Quasicategory]
    (hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X))
    (hConv : HasConvergentPostnikovTowers X) {F : Tower X} (hF : IsPostnikovTower F) :
    IsLimitDiagram (towerConeChart.{u} ≫ F) := by
  refine isLimitDiagram_towerConeChart_of_isPostnikovTower hTrunc ?_ hF
  rw [simplicialLeftConeDiagram_comp_towerConeChart]
  exact isFullyFaithful_restriction_of_hasConvergentPostnikovTowers hConv

/-- **HTT Remark 5.5.6.25 for ∞-topoi.** If Postnikov towers in an ∞-topos `X` are convergent,
then every Postnikov tower in `X` is a limit diagram. -/
theorem isLimitDiagram_of_isInfinityTopos_of_hasConvergentPostnikovTowers
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (hConv : HasConvergentPostnikovTowers X) {F : Tower X} (hF : IsPostnikovTower F) :
    IsLimitDiagram (towerConeChart.{u + 1} ≫ F) :=
  isLimitDiagram_of_hasConvergentPostnikovTowers
    (fun n ↦ hX.isReflectiveSubcategory_truncated (by omega)) hConv hF

end HigherToposTheory.PostnikovTowers
