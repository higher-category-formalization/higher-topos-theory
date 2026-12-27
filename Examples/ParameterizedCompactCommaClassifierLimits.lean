module

import HigherToposTheory.Chapter7.ParameterizedCompactCommaClassifierLimits
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The actual moving compact comma has one small classifier of the entire
pointed-to-index arrow over an independent moving presheaf parameter. Its
original final-vertex squares give limit cones over that whole product site. -/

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
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ × Fin 2
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let Q := q ▷ X
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let hT := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q (uncurry R) hQ
      let g := opFunctor.map (pullback.snd pointedSpacesProjection (Q ≫ uncurry R))
      ∃ hg : IsRightFibration g,
        let A := relativeDiagramDegreeCoresRightFibrationArrow
          ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
        ∃ c : (S ⊗ X).op.op ⊗ nerve D ⟶ spaces.{0},
          (∀ d, let c' := lift (𝟙 ((S ⊗ X).op.op)) (SSet.const (nerveEquiv.symm d)) ≫ c
                LeftFibrationCovariantZigzag (A.obj d)
                  (Over.mk (pullback.snd pointedSpacesProjection c'))) ∧
          ∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
            (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c)) := by
  intro S X R D
  let : X.Quasicategory := quasicategory_stdSimplex 1
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  obtain ⟨hg, c, -, hc, hlim⟩ :=
    exists_smallCoherentCovariantClassifier_parameterizedPresheafDiagonalArrow_limits hq R
  exact ⟨χ, J, q, hq, hg, c, hc, hlim⟩
