module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalGerbeMark
public import HigherToposTheory.Chapter7.RelativeBandFunctor.LocalGerbeSplitting
import HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialSourceFinality
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter5.RightAdjointEssentiallyLocallySmall

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.BandedGerbeBaseChange HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- HTT 7.2.2.26 (2), printed pp. 734–735. The marked arrow to K(A, m+3) receives
a weakly contractible space of maps from every banded (m+2)-gerbe admitting a section. -/
public theorem exists_pointedUniversalGerbe
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ) (A : CommGrp (discreteObjectsCategory X)) :
    let χ := relativeBandFunctor hX m
    let φ := fixedBandForget hX ht A
    let U := pullback.fst χ (nerveMap φ)
    let p := bandedGerbesTarget (m + 2) χ φ
    ∃ v : (bandedGerbes hX ht A m) _⦋0⦌,
      p.app (op ⦋0⦌) v = abelianEMTarget hX (m + 3) A ∧
      (bandedGerbesIncl (m + 2) χ φ).app (op ⦋0⦌) v = (abelianEMObject hX (m + 3) A).val ∧
      ∀ z : (bandedGerbes hX ht A m) _⦋0⦌,
        Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
          (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) z))) →
        IsWeaklyContractible (leftMappingSpace z v) := by
  intro χ φ U p
  obtain ⟨g₀, qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂, A_Y, hAY,
    qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂, bandg, v, ν,
    hArrow, hv, hg₁, hg₂, hν, -⟩ := exists_universalGerbeMark hX ht m A
  refine ⟨v, hv, hArrow, ?_⟩
  intro z ⟨s⟩
  let A₀ := HomotopyCategory.objEquiv A.X
  obtain ⟨qK, hqK, hlimK, p₁, p₂, h₁, h₂⟩ :=
    exists_binaryProductCone hX (p.app (op ⦋0⦌) z) (abelianEMTarget hX (m + 2) A)
  obtain ⟨a, -, H, ⟨i⟩⟩ := exists_markedTrivialProduct_of_section hX m ht
    A₀ A (Iso.refl _) z s hqK hlimK h₁ h₂
  let := (isRightFibration_bandedGerbes hX ht A m).innerFibration
  let : (bandedGerbes hX ht A m).Quasicategory := quasicategory_of_innerFibration p
  apply (isWeaklyContractible_leftMappingSpace_iff_of_iso_left (C := bandedGerbes hX ht A m) v i).mp
  obtain ⟨f₀, πS, adjS, qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂, A_S, hAS, α, hα₀, hu, hf,
    qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂, D, μ, hf₁, hf₂, hμ⟩ := H
  let S := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) f₀
  let Y := (unbandedGerbesTarget X (m + 2)).app (op ⦋0⦌) g₀
  let := sliceHomotopyCart hX S
  let := sliceHomotopyCart hX Y
  let := discSliceCart hX S
  let := discSliceBraided hX S
  refine isWeaklyContractible_leftMappingSpace_of_pointedBanding hX m ht f₀ g₀ πS adjS
    A₀ A (Iso.refl _) hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf
    hqKS hlimKS hKS₁ hKS₂ D hqgY hlimgY hgY₁ hgY₂ bandg a v μ ν hf₁ hf₂ hμ hg₁ hg₂ hν ?_
  rw [overcategoryArrow_unbandedGerbeSliceVertex, ← hg₁]
  have hfinal := (isEilenbergMacLaneObject_abelianEMObject hX (m + 3) A).1
  rw [← hArrow] at hfinal
  exact hfinal

end HigherToposTheory.RelativeBandFunctor
