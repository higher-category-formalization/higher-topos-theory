module

import HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSectionEvaluation
import all Examples.TrivialGerbeSource
import all Examples.EilenbergMacLaneObjects
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeSource
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeMappingSpace
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalMarkFromBanding
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingComparison
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CanonicalFixedBandMappingWithMarks
import all HigherToposTheory.Chapter7.RelativeBandFunctor.ClassifierMarkedVertices
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift
import all HigherToposTheory.Chapter7.RelativeBandFunctor.TrivialGerbeProductBanding
import all HigherToposTheory.Chapter7.BandedGerbeLemma72225
import all HigherToposTheory.Chapter7.RelativeBandFunctor.PointedUniversalGerbe

open HigherToposTheory.BandedGerbeFixedBandBridge
open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma72225
open HigherToposTheory.BandedGerbeArrowInvariance HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeMappingEquivalence HigherToposTheory.GerbeCohomologyClassification
open HigherToposTheory.UndercategoryMappingFiber LeanFormalizations.Quasicategories
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen


open HigherToposTheory HigherToposTheory.RelativeBandFunctor
open HigherToposTheory.Examples.TrivialGerbeSource HigherToposTheory.Examples.EilenbergMacLaneObjects

namespace HigherToposTheory.Examples.GerbeSectionEvaluation
noncomputable section
private instance : HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  isInfinityTopos_spaces.connectivityAmbient.hasFiniteProducts_discreteObjectsCategory
private instance : HasFiniteProducts spaces.{0}.HomotopyCategory :=
  ToposCohomologyGroups.hasFiniteProducts_homotopyCategory isInfinityTopos_spaces
attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A single section over the nonfinal base B(ℤ/2) works for all banded targets. -/
theorem uniformSection :
    let hX := isInfinityTopos_spaces.{0}
    let G := twoCoefficients
    let χ := relativeBandFunctor hX 0
    let U := pullback.fst χ (nerveMap (fixedBandForget hX isFinal_pt G))
    ∃ v : (bandedGerbes hX isFinal_pt G 0) _⦋0⦌,
      let f := U.app (op ⦋0⦌) v
      let S := (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f
      S = xB2 ∧ ¬ IsFinal spaces.{0} S ∧
      ∃ s : Edge (overcategoryVertex (Edge.id S)) (unbandedGerbeSliceVertex f),
      ∀ w : (bandedGerbes hX isFinal_pt G 0) _⦋0⦌,
        let g := U.app (op ⦋0⦌) w
        let Y := (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) g
        let a := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) (unbandedGerbeSliceVertex g)
        ∃ e : leftMappingSpace v w ⟶ leftMappingSpace S ((arrowEndpoint spaces.{0} 0).app (op ⦋0⦌) a),
          HasSimplicialHomotopyInverse e ∧ IsSectionEvaluation hX (χ := χ)
            (c₀ := finalBandObject hX isFinal_pt G) (φ := fixedBandForget hX isFinal_pt G)
            (hφ := faithful_fixedBandForget hX isFinal_pt G) (sectionShape s) (sectionShape_source s) a v w e := by
  intro hX G χ U
  let A := HomotopyCategory.objEquiv G.X
  let eA : G.X ≅ HomotopyCategory.mk A := Iso.refl _
  obtain ⟨g₀, qY, hqY, hlimY, πY₁, πY₂, hY₁, hY₂, A_Y, hAY,
    qgY, hqgY, hlimgY, πgY₁, πgY₂, hgY₁, hgY₂, bandg, -⟩ :=
    exists_universalGerbeMark hX isFinal_pt 0 G
  let Y := (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) g₀
  let := sliceHomotopyCart hX Y
  generalize hbase : xB2 = S
  let := sliceHomotopyCart hX S
  let := discSliceCart hX S
  let := discSliceBraided hX S
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS := constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨qK, hqK, hlimK, p₁, p₂, h₁, h₂⟩ :=
    exists_binaryProductCone hX S (abelianEMTarget hX 2 G)
  obtain ⟨f₀, hS, α, hα₀, hα₁, hu, hf, ⟨D⟩⟩ :=
    exists_trivialGerbeProductBanding hX 0 S A G eA πS adjS hqS hlimS hS₁ hS₂ A_S hAS hqK hlimK h₁ h₂
  subst hS
  let S := (unbandedGerbesTarget spaces.{0} 2).app (op ⦋0⦌) f₀
  let : (sliceAt spaces.{0} S).Quasicategory := quasicategory_simplicialOvercategory _
  let := sliceHomotopyCart hX S
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ α)) A_S.val
  obtain ⟨μ, -⟩ :=
    exists_canonicalFixedBandMappingSpaceComparison hX 0 isFinal_pt f₀ g₀ πS adjS A G eA
      hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu hf hqKS hlimKS hKS₁ hKS₂
      D.sphere D.pullback D.iso D.isMonHom hqgY hlimgY hgY₁ hgY₂ bandg
  let v := classifierVertexOfMark hX 0 f₀ μ
  have hfst : U.app (op ⦋0⦌) v = f₀ := classifierVertexOfMark_fst hX 0 f₀ μ
  have hprod : unbandedGerbeSliceVertex f₀ = overcategoryVertex p₁ := by
    change unbandedGerbeSliceVertex f₀ = SSet.yonedaEquiv (targetPoint ≫ α) at hu
    rw [hu, hα₁, SSet.yonedaEquiv_const]
  have h := higherUniformProductEvaluation hX isFinal_pt 0 G v (q := qK)
  dsimp only at h
  rw [hfst] at h
  refine ⟨v, ?_⟩
  dsimp only
  rw [hfst]
  refine ⟨rfl, ?_, h hqK hlimK (p₁ := p₁) (p₂ := p₂) h₁ h₂ hprod⟩
  rw [← hbase]
  exact not_isFinal_xB2

end
end HigherToposTheory.Examples.GerbeSectionEvaluation
