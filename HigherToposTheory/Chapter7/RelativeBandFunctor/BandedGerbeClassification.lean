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

import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassificationWithBand
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.BandComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.Connecting.ClassificationByBoundary

/-!
# Banded gerbes and cohomology

Use the connecting map of Remark 6.5.1.5 on the Eilenberg–Mac Lane arrow
as in the proof of Theorem 7.2.2.26. Restriction over a final object
gives the two projections of the representing span. The zero test uses
the inverse of the bijection induced by these same projections.
-/

open SSet.HomotopyCategory (homMk)
public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeMappingSpaces HigherToposTheory.CartesianConeTransport
universe u

namespace HigherToposTheory.RelativeBandFunctor

/-- The vertex is marked by the boundary of Remark 6.5.1.5 for the
Eilenberg–Mac Lane arrow. Use the fixed natural sphere comparison and
coefficient counit, and retain the identifying equation on the band. -/
def IsBoundaryMarked
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X))
    (v : (bandedGerbes hX ht A m) _⦋0⦌) : Prop :=
  RelativeHomotopyActionReconciliation.Degree.pinnedClassificationData hX ht m A
    (fun D ↦ MarksBand hX ht m A D v ∧ determinesMark hX ht m A D v)

set_option maxHeartbeats 1200000 in
/-- The correspondence of HTT 7.2.2.27 with its projected edge and section
criterion. The coefficient identification uses the fixed Eilenberg–Mac Lane
counit. Uniqueness refers to the displayed span. -/
theorem sectionClassificationOfBoundary
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    letI := abelianCohomologyAddCommGroup hX t (m + 3) A
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let p := bandedGerbesTarget (m + 2) χ φ
    let i := bandedGerbesIncl (m + 2) χ φ
    let E := bandedGerbes hX ht A m
    let K := abelianEMTarget hX (m + 3) A
    ∃ v : E _⦋0⦌, IsBoundaryMarked hX ht m A v ∧ IsFinal E v ∧ i.app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      let a := (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ E)
      let b := (SSet.const K : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let P := simplicialOvercategoryProjection a
      let Q := simplicialOvercategoryProjection b
      let j := (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
      let M := pullback (P ≫ p) j
      ∃ (hv : p.app (op ⦋0⦌) v = K) (h : a ≫ p = b) (l : M ⟶ pullback p j) (r : M ⟶ rightMappingSpace t K),
        trivialKanFibrations l ∧ trivialKanFibrations r ∧
        l ≫ pullback.fst p j = pullback.fst (P ≫ p) j ≫ P ∧
        r ≫ pullback.fst Q j = pullback.fst (P ≫ p) j ≫
          simplicialOvercategoryPostcomp a p ≫ eqToHom (congrArg simplicialOvercategory h) ∧
        ∃ e : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
          (∀ x : π₀ M, e (mapπ₀ r x) = mapπ₀ l x) ∧
          (∀ e' : abelianCohomologySet hX t (m + 3) A ≃ π₀ (pullback p j),
            (∀ x : π₀ M, e' (mapπ₀ r x) = mapπ₀ l x) → e' = e) ∧
          ∀ a₀ : (pullback p j) _⦋0⦌,
          let z := (pullback.fst p j).app (op ⦋0⦌) a₀
          (∃ (hz : p.app (op ⦋0⦌) z = t) (d : Edge z v),
            abelianCohomologySetEquivHom hX t (m + 3) A (e.symm (π₀.mk a₀)) =
              homMk ((d.map p).ofEq hz hv)) ∧
          (Nonempty (HomotopyCategory.mk t ⟶
            HomotopyCategory.mk ((arrowEndpoint X 0).app (op ⦋0⦌) (i.app (op ⦋0⦌) z))) ↔
            (Additive.ofMul (e.symm (π₀.mk a₀)) :
              Additive (abelianCohomologySet hX t (m + 3) A)) = 0) := by
  obtain ⟨g, σ, τ, P, υ, F, hF, W, B, k, he, hc, hk, G, T, h, J, hJ, hj, hm, paired⟩ :=
    RelativeHomotopyActionReconciliation.Degree.pinnedClassification hX ht m A
  obtain ⟨D, marked, hD⟩ := paired
  obtain ⟨v, h₁, h₂, hv⟩ := marked
  refine ⟨v, ?_, hv⟩
  exact ⟨g, σ, τ, P, υ, F, hF, W, B, k, he, hc, hk, G, T, h, J, hJ, hj, hm, D, ⟨h₁, h₂⟩, hD⟩

set_option maxHeartbeats 1200000 in
/-- HTT Corollary 7.2.2.27 for gerbes in degree `m + 2`. The comparison
is characterized by its action on the components of the representing span. -/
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
      ∃ v : E _⦋0⦌, IsBoundaryMarked hX ht m A v ∧ IsFinal E v ∧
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
  obtain ⟨v, hmark, hf, hi, _, h, l, r, hl, hr, h₁, h₂, e, acts, unique, _⟩ :=
    sectionClassificationOfBoundary hX ht m A
  exact ⟨e, v, hmark, hf, hi, h, l, r, hl, hr, h₁, h₂, acts, unique⟩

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
