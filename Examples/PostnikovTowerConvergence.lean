module

import all Examples.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.PostnikovTowerLimits
import HigherToposTheory.Chapter7.PostnikovTowerShift
import HigherToposTheory.Chapter7.PostnikovTowerLifts
import HigherToposTheory.Chapter7.PostnikovDiagonalConnectivity
import HigherToposTheory.Chapter7.PostnikovDiagonalSteps

/-!
# Postnikov pretowers of presheaves on a span

Let `X = P(a ← x → b)` be the ∞-topos of presheaves on the partially ordered set `a ← x → b`. It is
locally of homotopy dimension `≤ 0` (HTT Example 7.2.1.9), but its homotopy dimension is not at
most `0`. We check, for this `X`:

* every pretower `N(ℤ_{≥ 0})^op ⟶ X` has a limit, so Postnikov pretowers can be completed to limit
  towers (the input to HTT Proposition 5.5.6.26);
* every `τ≤k`-localization morphism, `k ≥ 0`, is `(k + 1)`-connective;
* Postnikov towers in `X` converge (HTT Proposition 7.2.1.10), conditional on the connectivity of
  the legs of limit towers with connective steps (the statement which the source proves by criterion
  (∗) of HTT Remark 5.5.6.27). The hypotheses on the ∞-topos and on its local homotopy dimension
  are met by `X`. By reindexing towers (the shifted tower `F(∞) → ⋯ → F(k + 1) → F(k)` of a limit
  tower is again a limit tower), it suffices to treat the leg `F(∞) ⟶ F(0)`;
* the inductive step of the source: for a limit tower `F` there is a limit tower `G` (the diagonal
  tower `F(∞) ×_{F(a)} F(∞)`) such that `F(∞) ⟶ F(0)` is `(m + 1)`-connective exactly when it is an
  effective epimorphism and `G(∞) ⟶ G(0)` is `m`-connective (HTT Proposition 6.5.1.18); and
  convergence relative to covers and to the connectivity of the steps of diagonal towers.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheoryExamples.PresheafHomotopyDimension
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial
open HigherToposTheory.PostnikovTowers (pretowerIndex pretowerIndexIncl IsPostnikovPretower
  HasConvergentPostnikovTowers)

namespace HigherToposTheoryExamples.PostnikovTowerConvergence

universe u

private theorem isInfinityTopos_presheaves (C : SSet.{u}) [C.Quasicategory] :
    IsInfinityTopos.{u, u + 1} (presheaves C) :=
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- Every pretower of presheaves on `a ← x → b` has a limit. -/
example (G : pretowerIndex.{1} ⟶ presheaves span) :
    ∃ c : simplicialLeftCone pretowerIndex.{1} ⟶ presheaves span,
      simplicialLeftConeDiagram.app pretowerIndex.{1} ≫ c = G ∧ IsLimitDiagram c :=
  (isInfinityTopos_presheaves span).exists_isLimitDiagram_pretower G

/-- A `τ≤k`-localization morphism of presheaves on `a ← x → b` is `(k + 1)`-connective. -/
example (k : ℕ) {x y : (presheaves span) _⦋0⦌} (f : Edge x y)
    (hf : IsLocalizationMorphism (truncatedObjectProperty (k : ℤ) (presheaves span))
      (SSet.yonedaEquiv.symm f.edge)) :
    IsNConnective (((k + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
  (isInfinityTopos_presheaves span).isNConnective_succ_of_isLocalizationMorphism k hf

/-- Postnikov towers of presheaves on `a ← x → b` converge if the legs of limit towers with
connective steps are connective, although the homotopy dimension of this ∞-topos is not at most
`0`. -/
example (hLeg : LimitTowerLegsConnective (presheaves span)) :
    (letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory;
      HasConvergentPostnikovTowers (presheaves span)) ∧
      ∃ t, IsFinal (presheaves span) t ∧ ¬ HasHomotopyDimensionLE (presheaves span) t 0 := by
  obtain ⟨t, ht⟩ := exists_isFinal_presheaves span
  exact ⟨(isInfinityTopos_presheaves span).hasConvergentPostnikovTowers_of_limitTowerLegsConnective
      (isLocallyOfHomotopyDimensionLE_zero_presheaves span) hLeg,
    t, ht, not_hasHomotopyDimensionLE_zero_span ht⟩

/-- A limit tower of presheaves on `a ← x → b` whose underlying pretower is a Postnikov pretower is
a Postnikov tower, under the same hypothesis. -/
example (hLeg : LimitTowerLegsConnective (presheaves span))
    (F : postnikovIndex.{1} ⟶ presheaves span) (hF : IsLimitTower F)
    (hP : IsPostnikovPretower (pretowerIndexIncl.{1} ≫ F)) : IsPostnikovTower F :=
  (isInfinityTopos_presheaves span).isPostnikovTower_of_isLimitTower hLeg hF hP

/-- Reindexing: for a limit tower `F` of presheaves on `a ← x → b` and every `k`, the shifted
tower `F(∞) → ⋯ → F(k + 1) → F(k)` is a limit tower whose leg at `j` is the leg of `F` at `j + k`.
-/
example (F : postnikovIndex.{1} ⟶ presheaves span) (hF : IsLimitTower F) (k j : ℕ)
    (n : WithBot (WithTop ℕ)) :
    (letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory;
      IsLimitTower (shiftTower F k)) ∧
      (IsNConnective n (towerLeg (shiftTower F k) j) ↔ IsNConnective n (towerLeg F (j + k))) :=
  letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory
  ⟨hF.shift k, isNConnective_towerLeg_shift_iff F k j n⟩

/-- Postnikov towers of presheaves on `a ← x → b` converge if the base legs of limit towers with
`(m + j)`-connective steps are `m`-connective. -/
example (h : ∀ m : ℕ, LimitTowerBaseConnective (presheaves span) m) :
    letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers (presheaves span) :=
  (isInfinityTopos_presheaves span).hasConvergentPostnikovTowers_of_limitTowerBaseConnective
    (isLocallyOfHomotopyDimensionLE_zero_presheaves span) h

/-- Lifting through a limit tower of presheaves on `a ← x → b`: morphisms `x ⟶ F(k)` which are
compatible up to homotopy with the steps of the tower come from one morphism `x ⟶ F(∞)`. -/
example (F : postnikovIndex.{1} ⟶ presheaves span) (hF : IsLimitTower F)
    {x : (presheaves span) _⦋0⦌}
    (ψ : ∀ k : ℕ, Edge x (F.app (op ⦋0⦌) (postnikovNatVertex.{1} k)))
    (hψ : ∀ k : ℕ, SSet.HomotopyCategory.homMk (ψ (k + 1)) ≫
      SSet.HomotopyCategory.homMk (towerStep F k) = SSet.HomotopyCategory.homMk (ψ k)) :
    ∃ φ : Edge x (F.app (op ⦋0⦌) postnikovTopVertex.{1}), ∀ k : ℕ,
      SSet.HomotopyCategory.homMk φ ≫ SSet.HomotopyCategory.homMk (towerLeg F k) =
        SSet.HomotopyCategory.homMk (ψ k) :=
  letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory
  hF.exists_lift ψ hψ

/-- The case `m = 0` for presheaves on `a ← x → b`, relative to covers by objects with lifts along
`0`-connective morphisms. -/
example (hCover : ∀ y : (presheaves span) _⦋0⦌, ∃ (W : (presheaves span) _⦋0⦌) (c : Edge W y),
      IsEffectiveEpimorphism c ∧ HasNConnectiveLifts (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W) :
    LimitTowerBaseConnective (presheaves span) 0 :=
  limitTowerBaseConnective_zero_of_covers (isInfinityTopos_presheaves span).connectivityAmbient 0
    hCover

/-- The diagonal tower of a limit tower of presheaves on `a ← x → b` and HTT Proposition 6.5.1.18
for the leg `F(∞) ⟶ F(0)`. -/
example (F : postnikovIndex.{1} ⟶ presheaves span) (hF : IsLimitTower F) :
    ∃ G : postnikovIndex.{1} ⟶ presheaves span, IsLimitTower G ∧ ∀ m : ℕ,
      (IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg F 0) ↔
        IsEffectiveEpimorphism (towerLeg F 0) ∧
          IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) (towerLeg G 0)) :=
  hF.exists_diagonalTower_isNConnective_succ_iff (isInfinityTopos_presheaves span).connectivityAmbient
    (isInfinityTopos_presheaves span).exists_isLimitDiagram_horn22

/-- HTT Proposition 7.2.1.10 for presheaves on `a ← x → b`, relative to covers by objects with lifts
along `0`-connective morphisms and to the connectivity of the steps of diagonal towers. -/
example (hCover : ∀ y : (presheaves span) _⦋0⦌, ∃ (W : (presheaves span) _⦋0⦌) (c : Edge W y),
      IsEffectiveEpimorphism c ∧ HasNConnectiveLifts (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W)
    (hStep : DiagonalTowerStepsConnective (presheaves span)) :
    letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers (presheaves span) :=
  (isInfinityTopos_presheaves span).hasConvergentPostnikovTowers_of_covers (n := 0)
    (isLocallyOfHomotopyDimensionLE_zero_presheaves span) hCover hStep

/-- The steps of diagonal towers of presheaves on `a ← x → b` are connective, given that squares with
two parallel equivalences are pullback squares (Book PR #1147). -/
example (hEq : PullbackOfParallelEquivalences (presheaves span)) :
    DiagonalTowerStepsConnective (presheaves span) :=
  diagonalTowerStepsConnective (isInfinityTopos_presheaves span).connectivityAmbient
    (isInfinityTopos_presheaves span).exists_isLimitDiagram_horn22 hEq

/-- HTT Proposition 7.2.1.10 for presheaves on `a ← x → b`, relative to covers by objects with lifts
along `0`-connective morphisms and to Book PR #1147. -/
example (hCover : ∀ y : (presheaves span) _⦋0⦌, ∃ (W : (presheaves span) _⦋0⦌) (c : Edge W y),
      IsEffectiveEpimorphism c ∧ HasNConnectiveLifts (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) W)
    (hEq : PullbackOfParallelEquivalences (presheaves span)) :
    letI := (isInfinityTopos_presheaves span).connectivityAmbient.quasicategory
    HasConvergentPostnikovTowers (presheaves span) :=
  (isInfinityTopos_presheaves span).hasConvergentPostnikovTowers_of_covers_of_parallelEquivalences (n := 0)
    (isLocallyOfHomotopyDimensionLE_zero_presheaves span) hCover hEq

end HigherToposTheoryExamples.PostnikovTowerConvergence
