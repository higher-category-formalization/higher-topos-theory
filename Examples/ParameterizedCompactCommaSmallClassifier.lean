module

import HigherToposTheory.Chapter7.ParameterizedCompactCommaSmallClassifier
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The original moving compact comma and the independent moving empty-to-point
parameter share one relative degree classifier in the original universe. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S spaces.{0} := curry (snd S X ≫ baseChange)
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection (q ▷ X) (uncurry R) hQ
      ∃ c : (S ⊗ X).op.op ⊗ nerve D ⟶ spaces.{0},
        ∀ d, let c' := lift (𝟙 ((S ⊗ X).op.op)) (SSet.const (nerveEquiv.symm d)) ≫ c
             LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hp).obj d)
               (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro S X R D
  let : X.Quasicategory := quasicategory_stdSimplex 1
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonal hq R⟩
