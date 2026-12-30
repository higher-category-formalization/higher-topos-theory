module

import HigherToposTheory.Chapter7.WielandOrbitCharts

/-! The level-one translation at `p = 2` changes a section transported
through the chosen orbit chart, even after composition into the finite action. -/

open CategoryTheory Opposite
open HigherToposTheory.WielandProfiniteSite SieveComponents

namespace HigherToposTheoryExamples.WielandOriginalOrbitCharts

noncomputable section

private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev inclusion := orbitInclusion 2
private abbrev X := inclusion.obj U
private abbrev c := probeBranch 2 (𝟙 X)
private abbrev R : Sieve X := ⊤
private abbrev τ : U ⟶ U := translate 1 1

private def chartArrow : U ⟶ ⟨finiteOrbitLevel 2 X c⟩ :=
  inclusion.preimage (probeFactor 2 (𝟙 X) ≫ (branchChart 2 X c).inv)

private theorem chartArrow_comp :
    inclusion.map chartArrow ≫ finiteOrbitι 2 X c = 𝟙 X := by
  rw [chartArrow, Functor.map_preimage, ← branchChart_hom_comp_branchι 2 X c,
    Category.assoc, Iso.inv_hom_id_assoc, probeFactor_comp]

private def sectionAtOne : (orbitChartSieve 2 R c).functor.obj (op U) :=
  ⟨chartArrow, (mem_orbitChartSieve 2 R c chartArrow).2 trivial⟩

private def restrictedSection : (orbitChartSieve 2 R c).functor.obj (op U) :=
  (orbitChartSieve 2 R c).functor.map τ.op sectionAtOne

/-- The chart comparison sends the two sections, over the finite action, to
the identity and to the actual nonidentity translation. -/
example :
    let app := (orbitChartSieveIso 2 R c).hom.app (op U)
    (app sectionAtOne).val ≫ branchι 2 X c = 𝟙 X ∧
      (app restrictedSection).val ≫ branchι 2 X c = inclusion.map τ ∧
      (app restrictedSection).val ≫ branchι 2 X c ≠ (app sectionAtOne).val ≫ branchι 2 X c := by
  dsimp only
  have h₁ : ((orbitChartSieveIso 2 R c).hom.app (op U) sectionAtOne).val ≫
      branchι 2 X c = 𝟙 X := by
    rw [chartSieveIso_hom_apply, Category.assoc, branchChart_hom_comp_branchι]
    exact chartArrow_comp
  have hτ : ((orbitChartSieveIso 2 R c).hom.app (op U) restrictedSection).val ≫
      branchι 2 X c = inclusion.map τ := by
    rw [chartSieveIso_hom_apply, Category.assoc, branchChart_hom_comp_branchι]
    change inclusion.map (τ ≫ chartArrow) ≫ finiteOrbitι 2 X c = _
    rw [Functor.map_comp, Category.assoc, chartArrow_comp, Category.comp_id]
  refine ⟨h₁, hτ, ?_⟩
  rw [hτ, h₁]
  intro h
  have he : τ = 𝟙 U := inclusion.map_injective (h.trans (inclusion.map_id U).symm)
  have hz := congrArg (fun f : U ⟶ U ↦ f.toFun 0) he
  change τ.toFun 0 = (0 : ZMod (2 ^ 1)) at hz
  rw [translate_zero_apply] at hz
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hz

end
end HigherToposTheoryExamples.WielandOriginalOrbitCharts
