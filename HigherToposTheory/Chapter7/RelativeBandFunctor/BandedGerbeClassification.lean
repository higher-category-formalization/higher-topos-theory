module
import HigherToposTheory.Chapter7.HeytingVanishing
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import HigherToposTheory.Chapter6.CartesianConeTransport
import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

import HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalGerbeClass
public import HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbe
public import HigherToposTheory.Chapter7.AbelianSheafCohomology
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

/-!
# Banded gerbes and cohomology

Restrict the representing span of Theorem 7.2.2.26 to a final object.
Both projections induce bijections on components. The right projection
is postcomposition with the banded projection, fixing the direction of
the classification even when the cohomology set has automorphisms.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.CartesianConeTransport
universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- Towards HTT Corollary 7.2.2.27. For every degree `m + 2`, the cohomology set
in degree `m + 3` classifies banded gerbes over the final object. The bijection
is uniquely characterized by its value on every component of the displayed span.
This fixes the marked vertex for the comparison. Identifying its marking
with the connecting isomorphism in 7.2.2.26 is a separate obligation. -/
theorem exists_bandedGerbeClassification
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
    ∃ e : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
      ∃ v : E _⦋0⦌, IsFinal E v ∧
        (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
        let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
        let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
        let P := simplicialOvercategoryProjection a
        let Q := simplicialOvercategoryProjection b
        let M := pullback (P ≫ p) j
        ∃ (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ HigherToposTheory.rightMappingSpace t K),
          trivialKanFibrations l ∧ trivialKanFibrations r ∧
          l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
          r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
            simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
          (∀ x : π₀ M, e (mapπ₀ r x) = mapπ₀ l x) ∧
          ∀ e' : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
            (∀ x : π₀ M, e' (mapπ₀ r x) = mapπ₀ l x) → e' = e := by
  intro χ φ p E K j
  obtain ⟨v, hv, hi, hf, _⟩ := representable_bandedGerbesTarget hX ht m A
  let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
  let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have h : a ≫ p = b := (SSet.const_comp v p).trans (congrArg (fun k ↦ SSet.const k) hv)
  obtain ⟨l, r, hl, hr, h₁, _, h₂, _⟩ :=
    canonicalFibreSpan (isRightFibration_bandedGerbes hX ht A m) hf t b h
  let L := Equiv.ofBijective (mapπ₀ l) (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hl))
  let R := Equiv.ofBijective (mapπ₀ r) (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    (hasSimplicialHomotopyInverse_of_trivialKanFibrations hr))
  have acts (x) : (R.symm.trans L) (R x) = L x := congrArg L (R.symm_apply_apply x)
  refine ⟨R.symm.trans L, v, hf, hi, h, l, r, hl, hr, h₁, h₂, acts, ?_⟩
  intro e' he
  apply Equiv.ext
  intro y
  obtain ⟨x, rfl⟩ := R.surjective y
  exact (he x).trans (acts x).symm

/-- The fibre is a Kan complex, so a single edge in the fibre witnesses
equivalence of two banded gerbes. Equality of classes is exactly this relation. -/
theorem bandedGerbeClass_eq_iff
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    let p := bandedGerbesTarget (m + 2) (relativeBandFunctor hX m) (fixedBandForget hX ht A)
    let F := pullback p (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
    F.KanComplex ∧ ∀ x y : F _⦋0⦌, π₀.mk x = π₀.mk y ↔ Nonempty (F.Edge x y) := by
  intro p F
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  let : F.KanComplex := kanComplex_pullback_of_rightFibrations p
    ((isRightFibration_iff_rightFibrations p).1 (isRightFibration_bandedGerbes hX ht A m)) _
  exact ⟨inferInstance, fun x y ↦ piZero_mk_eq_iff_nonempty_edge x y⟩

end HigherToposTheory.RelativeBandFunctor
