module

import HigherToposTheory.Chapter5.PrRLimitsUnconditional
import Examples.PresentableRightLimits

/-!
# Examples for HTT Proposition 5.5.3.3(1) and HTT Theorem 5.5.3.18

1. **A presentable fibration from a diagram in `Pr^R`.** The functor
   `topInclusion : [0] → {false < true}` of `Examples.PresentableRightLimits` is an edge of `Pr^R`.
   By HTT Proposition 5.5.3.3(1) (`presentableFibrationClassification`), the Cartesian fibration
   over `Δ[1]ᵒᵖ` classified by its opposite is a presentable fibration, with fibers `[0]` and
   `{false < true}`.
2. **HTT Theorem 5.5.3.18 without hypotheses.** Every small diagram in `Pr^R` has a limit cone in
   `Pr^R` whose image in `Ĉat∞` is a limit cone; in particular the nonconstant diagram
   `topInclusion` does.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

/-- The Cartesian fibration over `Δ[1]ᵒᵖ` classified by the opposite of the diagram
`topInclusion` in `Pr^R` is a presentable fibration. -/
example : PresentableSectionLocalization.IsPresentableFibration.{0, 2}
    (cartesianClassifierPullback (opFunctor.map (topDiagram ≫ prR.{0}.ι))).hom.hom := by
  let χ := opFunctor.map (topDiagram ≫ prR.{0}.ι)
  refine (presentableFibrationClassification (cartesianClassifierPullback χ) χ
    (cartesianClassifierPullback_rlp χ)
    (cartesianFibrationClassifiedBy_cartesianClassifierPullback χ)).2 ?_
  refine ⟨Subcomplex.lift χ ?_, Subcomplex.lift_ι _ _⟩
  rintro n _ ⟨x, rfl⟩
  exact (topDiagram.app _ x).2

/-- **HTT Theorem 5.5.3.18.** Every small diagram in `Pr^R` has a limit in `Pr^R` which is also a
limit in `Ĉat∞`. -/
example {K : SSet.{u + 2}} [FunctorToTypes.Small.{u} K] (d : K ⟶ (prR.{u} : SSet.{u + 2})) :
    ∃ q : simplicialLeftCone K ⟶ (prR.{u} : SSet.{u + 2}),
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q ∧
        IsLimitDiagram (q ≫ prR.{u}.ι) := by
  obtain ⟨hAdm, hPres⟩ := admitsSmallLimits_prR_and_preservesSmallLimits_ι.{u}
  obtain ⟨q, hq, hlim⟩ := hAdm d
  exact ⟨q, hq, hlim, hPres q hlim⟩

private theorem small_stdSimplex_one' : FunctorToTypes.Small.{0} (Δ[1] : SSet.{2}) := by
  intro d
  let : Finite ((Δ[1] : SSet.{2}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  infer_instance

/-- The nonconstant diagram `topInclusion` in `Pr^R` has a limit cone in `Pr^R` whose image in
`Ĉat∞` is a limit cone. -/
example : ∃ q : simplicialLeftCone (Δ[1] : SSet.{2}) ⟶ (prR.{0} : SSet.{2}),
    simplicialLeftConeDiagram.app _ ≫ q = topDiagram ∧ IsLimitDiagram q ∧
      IsLimitDiagram (q ≫ prR.{0}.ι) := by
  obtain ⟨hAdm, hPres⟩ := admitsSmallLimits_prR_and_preservesSmallLimits_ι.{0}
  obtain ⟨q, hq, hlim⟩ := @hAdm (Δ[1] : SSet.{2}) small_stdSimplex_one' topDiagram
  exact ⟨q, hq, hlim, hPres q hlim⟩

end HigherToposTheory.Examples
