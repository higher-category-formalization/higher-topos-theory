module

import HigherToposTheory.Chapter7.RelativeBandFunctor.BandedGerbeClassification
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter7.AbelianSheafCohomology
import HigherToposTheory.Chapter3.UniversalRightFibrationRepresentability
import HigherToposTheory.Chapter2.TrivialKanSimplexLifts
import HigherToposTheory.Chapter6.VanishingHomotopyTruncatedMaps
import HigherToposTheory.Chapter7.ConnectedPointedObjects

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.GerbeCohomologyClassification HigherToposTheory.RelativeBandFunctor
open LeanFormalizations.Quasicategories
open scoped Simplicial
universe u


private instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory

private instance : HasFiniteProducts spaces.{0}.HomotopyCategory :=
  ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/- In spaces a coefficient with nontrivial global sections can still have
only one class of banded 2-gerbes. Any two such gerbes admit a comparison
over the identity of the point preserving the specified band. -/
example :
    let hX := isInfinityTopos_spaces.{0}
    let t := spaces.ofKan onePointSpace
    ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX t 0 A) ∧
      let p := bandedGerbesTarget 2 (relativeBandFunctor hX 0)
        (fixedBandForget hX isFinal_onePointSpace A)
      let F := pullback p (SSet.const t : (Δ[0] : SSet.{1}) ⟶ spaces.{0})
      ∀ x y : F _⦋0⦌, Nonempty (F.Edge x y) := by
  intro hX t
  obtain ⟨A, hA⟩ : ∃ A : CommGrp (discreteObjectsCategory spaces.{0}),
      Nontrivial (abelianCohomologySet hX (spaces.ofKan onePointSpace) 0 A) := by
    by_contra! h
    apply not_hasAbelianCohomologicalDimensionLE_bot_spaces isFinal_onePointSpace.{0}
    rintro (_ | k) _ B
    · exact h B
    · exact hasAbelianCohomologicalDimensionLE_zero_spaces isFinal_onePointSpace
        (k + 1) (WithBot.coe_lt_coe.mpr (Nat.succ_pos k)) B
  refine ⟨A, hA, ?_⟩
  intro p F x y
  obtain ⟨e, _⟩ := exists_bandedGerbeClassification hX isFinal_onePointSpace 0 A
  have h₃ : Subsingleton (abelianCohomologySet hX t 3 A) :=
    hasAbelianCohomologicalDimensionLE_zero_spaces isFinal_onePointSpace 3
      (WithBot.coe_lt_coe.mpr (by decide : (0 : ℕ) < 3)) A
  apply ((bandedGerbeClass_eq_iff hX isFinal_onePointSpace 0 A).2 x y).mp
  exact e.symm.injective (h₃.elim _ _)

/- Along a family of banded gerbes parametrized by the walking arrow,
the two endpoints determine the same cohomology class. Conversely,
equal classes admit a comparison inside the fixed-band fibre. The zero
class of this same comparison detects the existence of a section. -/
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let F := pullback p j
    ∃ v : (bandedGerbes hX ht A m) _⦋0⦌, IsBoundaryMarked hX ht m A v ∧
    ∃ c : π₀ F ≃ abelianCohomologySet hX t (m + 3) A,
      (∀ x y : F _⦋0⦌, c (π₀.mk x) = c (π₀.mk y) ↔ Nonempty (F.Edge x y)) ∧
      ∀ x : F _⦋0⦌,
        let z := (pullback.fst p j).app (op ⦋0⦌) x
        let f := (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) z
        Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) f)) ↔
          (Additive.ofMul (c (π₀.mk x)) : Additive (abelianCohomologySet hX t (m + 3) A)) = 0 := by
  intro χ φ p j F
  obtain ⟨v, hmark, _, _, _, _, _, _, _, _, _, _, e, _, _, criterion⟩ :=
    sectionClassificationOfBoundary hX ht m A
  refine ⟨v, hmark, e.symm, fun x y ↦ ?_, fun x ↦ (criterion x).2⟩
  rw [e.symm.injective.eq_iff]
  exact (bandedGerbeClass_eq_iff hX ht m A).2 x y
