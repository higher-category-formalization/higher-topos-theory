module

import all Examples.OriginalHemisphereTargetFinalTransport
import all HigherToposTheory.Chapter6.OriginalHemisphereInitialTargetFinal

/-!
# Moving `B(ℤ/2) → *` witness for initial-chart target finality and strict restriction edge

Instantiates `initialTargetIdentity_isHFinal` and
`exists_initialRestrictionTargetEdge` on the moving `B(ℤ/2) → *` model (nonzero
winding translation `c ≫ productTranslationClass.hom ≠ c`) for arbitrary degree
`i : ℕ` without any terminality assumption: on the initial chart arrow
`e₀ = targetChartEdge (𝟙 BG) q (ambientSliceChart ambientCommonTriangle.Z)`,
`targetIdentityPoint` is final in `fatHemisphereTarget e₀ i` and is the `δ 0`
endpoint of an explicit 1-simplex `L₀` starting at the literal strict
restricted coordinates `(strictEquatorCoordinate, strictUpperCoordinate)` with
apex edge `(strictSliceNerveEdge (targetStrictRestriction (𝟙 BG) q i)).val ≫
ambientSliceChart ambientCommonTriangle.Z`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve KanAmbientComparison

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory
  quasicategory_fatOvercategory

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

/-- On the moving `B(ℤ/2) → *` model (with nontrivial winding translation
`c ≫ productTranslationClass.hom ≠ c`), for every degree `i : ℕ` without
terminality, the initial identity target point is final in
`fatHemisphereTarget e₀ i` and is connected by an explicit 1-simplex `L₀` from
the literal strict restricted coordinates along the strict restriction edge. -/
theorem degreeOne_initialTargetFinal_and_restrictionEdge (i : ℕ) :
    let J := ambientSliceChart ambientCommonTriangle.Z
    let e₀ := targetChartEdge (𝟙 BG) q J
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    c ≫ productTranslationClass.hom ≠ c ∧
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (targetIdentityPoint (𝟙 BG) q i J)) ∧
    ∃ L₀ : (Δ[1] : SSet.{1}) ⟶ fatHemisphereTarget e₀ i,
      (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetEquator e₀ i =
        strictEquatorCoordinate (𝟙 BG) q i J ∧
      (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetUpper e₀ i =
        strictUpperCoordinate (𝟙 BG) q i J ∧
      stdSimplex.δ (0 : Fin 2) ≫ L₀ = targetIdentityPoint (𝟙 BG) q i J ∧
      fatJoinInl (Δ[1] : SSet.{1}) (Δ[1] : SSet.{1}) ≫
          (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{1})
            (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        (strictSliceNerveEdge (targetStrictRestriction (𝟙 BG) q i)).val ≫ J := by
  intro J e₀ c
  have hc : IsIso c := strictSourceProductEdge_isIso (𝟙 BG) q 0
  have hmove : c ≫ productTranslationClass.hom ≠ c := by
    intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  have hJ : categoricalEquivalences J := ambientSliceChart_equivalence _
  obtain ⟨L₀, hEq, hUp, hEnd, _, hApex, _⟩ := exists_initialRestrictionTargetEdge (𝟙 BG) q i J hJ
  exact ⟨hmove, initialTargetIdentity_isHFinal (𝟙 BG) q i J hJ,
    L₀, hEq, hUp, hEnd, hApex⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
