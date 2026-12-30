module

public import HigherToposTheory.Chapter7.PostnikovTowerExtension
public import HigherToposTheory.Chapter5.PostnikovTowers
public import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
public import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all HigherToposTheory.Chapter7.PostnikovTowerExtension
import all HigherToposTheory.Chapter5.PostnikovTowers
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart

/-!
# Towers as limit cones and the conditions of HTT Proposition 5.5.6.26

This module presents a tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` as a cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` over
its underlying pretower and states the two conditions of
[HTT Proposition 5.5.6.26](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=517)
(April 9, 2017, printed p. 499). Pretowers, Postnikov pretowers, the forgetful functor
`φ : Post⁺(X) ⟶ Post(X)` and the convergence of Postnikov towers (HTT Definition 5.5.6.23) are
those of `HigherToposTheory.Chapter5.PostnikovTowers`: `PostnikovTowers.pretowerIndex`,
`PostnikovTowers.IsPostnikovPretower`, `PostnikovTowers.postnikovTowerForget` and
`PostnikovTowers.HasConvergentPostnikovTowers`.

## Main definitions

* `towerLeftConeIso`: the identification `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ≅ N(ℤ_{≥ 0}^∞)^op` of
  `topFlagLeftConeChart`, with cone point `∞`.
* `towerCone F`: the cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` presented by a tower `F`.
* `IsLimitTower F`: the tower `F` is a limit diagram.
* `PostnikovCriterion X`: the two conditions of HTT Proposition 5.5.6.26 on towers, (1) being a
  Postnikov tower and (2) being a limit diagram with Postnikov underlying pretower, are
  equivalent for every tower.

## Main results

* `simplicialLeftConeDiagram_towerCone` and `simplicialLeftConePoint_towerCone`: the cone
  presentation of a tower has base its underlying pretower and cone point its value at `∞`.
-/
public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp)
open scoped Simplicial
open HigherToposTheory.PostnikovTowers (pretowerNerve pretowerIndex pretowerIndexIncl
  IsPostnikovPretower)

universe u

namespace HigherToposTheory

noncomputable section

local notation "iv" => SSet.stdSimplex.obj₀Equiv.symm

/-! ### Towers as cones over their pretowers -/

/-- The identification `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ≅ N(ℤ_{≥ 0}^∞)^op` of the tower index with the left
cone on the pretower index, with cone point `∞`. -/
abbrev towerLeftConeIso : simplicialLeftCone pretowerIndex.{u} ≅ postnikovIndex.{u} :=
  EndpointChain.topFlagLeftConeChart (ULift.{u} ℕ)

/-- The base of the cone chart is the inclusion `N(ℤ_{≥ 0})^op ⊆ N(ℤ_{≥ 0}^∞)^op`. -/
@[reassoc (attr := simp)]
theorem simplicialLeftConeDiagram_towerLeftConeIso :
    simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerLeftConeIso.{u}.hom =
      pretowerIndexIncl.{u} := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv =
        opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInl pretowerNerve.{u} (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq]
    exact (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_fixed _ _).symm
  change LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom) = _
  rw [reassoc_of% h]
  exact ((opFunctor.map_comp (simplicialRightConeDiagram.app pretowerNerve.{u})
    (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom).symm.trans
      (congrArg opFunctor.map (EndpointChain.topFlagRightConeChart_base (ULift.{u} ℕ))))

/-- The cone point of the cone chart is `∞`. -/
@[reassoc (attr := simp)]
theorem simplicialLeftConePoint_towerLeftConeIso :
    simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerLeftConeIso.{u}.hom =
      SSet.const postnikovTopVertex.{u} := by
  have h : LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      (LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv =
        (stdSimplex.opIso ⦋0⦌).inv ≫
          opFunctor.map (LeanFormalizations.Quasicategories.simplicialJoinInr pretowerNerve.{u} (Δ[0] : SSet.{u})) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso_free, Iso.inv_hom_id_assoc]
  change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) pretowerIndex.{u} ≫
      ((LeanFormalizations.Quasicategories.oppositeUnderJoinSimplexIso pretowerNerve.{u} ⦋0⦌).inv ≫
        opFunctor.map (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom) = _
  rw [reassoc_of% h]
  have ha := (opFunctor.map_comp (simplicialRightConePoint.app pretowerNerve.{u})
    (EndpointChain.topFlagRightConeChart (ULift.{u} ℕ)).hom).symm.trans
      (congrArg opFunctor.map (EndpointChain.topFlagRightConeChart_apex (ULift.{u} ℕ)))
  refine (congrArg ((stdSimplex.opIso ⦋0⦌).inv ≫ ·) ha).trans ?_
  apply SSet.yonedaEquiv.injective
  rfl

/-- The cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` presented by a tower `F`. -/
def towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftCone pretowerIndex.{u} ⟶ X :=
  towerLeftConeIso.{u}.hom ≫ F

/-- The base of the cone of a tower is its underlying pretower. -/
@[simp]
theorem simplicialLeftConeDiagram_towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftConeDiagram.app pretowerIndex.{u} ≫ towerCone F = pretowerIndexIncl.{u} ≫ F := by
  rw [towerCone, simplicialLeftConeDiagram_towerLeftConeIso_assoc]

/-- The cone point of the cone of a tower is its value at `∞`. -/
@[simp]
theorem simplicialLeftConePoint_towerCone {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) :
    simplicialLeftConePoint.app pretowerIndex.{u} ≫ towerCone F =
      SSet.const (F.app (op ⦋0⦌) postnikovTopVertex.{u}) := by
  rw [towerCone, simplicialLeftConePoint_towerLeftConeIso_assoc, SSet.const_comp]

/-- **HTT Proposition 5.5.6.26 (2)**: the tower `F : N(ℤ_{≥ 0}^∞)^op ⟶ X` *is a limit*: as a
cone `Δ⁰ ⋆ N(ℤ_{≥ 0})^op ⟶ X` with cone point `F(∞)`, it is a limit diagram. -/
@[expose]
def IsLimitTower {X : SSet.{u}} (F : postnikovIndex.{u} ⟶ X) : Prop :=
  IsLimitDiagram (towerCone F)

/-- The two conditions of **HTT Proposition 5.5.6.26** on a tower `F`:
(1) `F` is a Postnikov tower, and (2) `F` is a limit diagram whose underlying pretower is a
Postnikov pretower. `PostnikovCriterion X` says that they are equivalent for every tower. -/
@[expose]
def PostnikovCriterion (X : SSet.{u}) : Prop :=
  ∀ F : postnikovIndex.{u} ⟶ X,
    IsPostnikovTower F ↔ IsLimitTower F ∧ IsPostnikovPretower (pretowerIndexIncl.{u} ≫ F)

end

end HigherToposTheory
