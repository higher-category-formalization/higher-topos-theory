module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientCylinder
import all HigherToposTheory.Chapter7.ClassicalEtaleCompletedSourceFamily
import all HigherToposTheory.Chapter7.HypercoverCompletedCoefficientPath
import all Examples.ClassicalEtaleCech
import all Examples.ClassicalEtalePostnikovNaturality
import HigherToposTheory.Chapter1.DiscreteSpaces

/-! The original Boolean flip on the bounded refinement of the étale Čech chart. -/

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HypercoverIndex HoyoisTestSpaceNaturality

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- The Boolean flip gives a distinct interval in the coefficient direction at an
original bounded stage, and the whole chart recovers the literal coefficient map. -/
private theorem movingCoefficientCylinder :
    let J := topology movingBase
    let X := ⊤_ (Site movingBase)
    ∃ d : BoundedSplitHypercover.Index J X,
      let i := opObjEquiv.symm (boundedVertex J X d)
      let s := lift (SSet.const i) (𝟙 (Δ[1] : SSet.{1}))
      s ≫ coefficientCylinderInProduct J (X := X) boolFlip ≠
        s ≫ coefficientCylinderInProduct J (X := X) (𝟙 (discreteKan Bool)) ∧
      coefficientCylinderInProduct J (X := X) boolFlip ≫
          coefficientToChart J (terminalIsTerminal (C := Site movingBase)) =
        (completedCoefficientPath _ J X (constantCoefficientDiagram _ boolFlip)).h := by
  obtain ⟨b, _, _, _, _⟩ := movingCechRefinements
  obtain ⟨d, _⟩ := exists_bounded_refinement b.obj
  refine ⟨d, ?_, coefficientChartCylinder _ _ boolFlip⟩
  intro h
  have e := congrArg (· ≫ snd _ _) h
  simp only [coefficientCylinderInProduct, Category.assoc, whiskerLeft_snd] at e
  exact boolFlip_edge_ne_id (SSet.yonedaEquiv.symm.injective e)

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
