module

import HigherToposTheory.Chapter7.ParameterizedCompactCommaUnpointedClassifier
import HigherToposTheory.Chapter7.CompactCommaClassifierSlice
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The whole pointed arrow of the original moving compact comma gives a
family in the actual slice over its fixed presheaf diagram. -/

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
      ∃ c₀ : S.op.op ⊗ nerve ((AsSmall.{1} SimplexCategory)ᵒᵖ) ⟶ spaces.{0},
        ∃ hg : IsRightFibration g,
          let A := relativeDiagramDegreeCoresRightFibrationArrow
            ((isRightFibration_iff_rightFibrations _).1 hg) hQ hT
          ∃ c : (S ⊗ X).op.op ⊗ nerve D ⟶ spaces.{0},
            LeftFibrationCovariantZigzag (Over.mk (relativeNerveOverProjection A))
              (Over.mk (pullback.snd pointedSpacesProjection c)) ∧
            (∀ n, IsLimitDiagram (chosenSmallRelativeNerveClassifyingCone
              (((S ⊗ X).op.op ◁ nerveMap (finalVertexSquareIndex n)) ≫ c))) ∧
            let K := (simplexCategoryNerve.{1}).op
            let P := functorSimplicialSet S spaces.{0}
            let I := (functorSimplicialSetVertexEquiv K P).symm (compactCommaPresheafClassifierDiagram c₀)
            let W := functorSimplicialSet K P
            ∃ (b : X ⟶ (ihom (Δ[1] : SSet.{1})).obj W)
              (d : X ⟶ InternalLeftFibration.DiagramSlice I),
              AreHomotopic (curry (parameterizedCompactCommaPresheafDiagramArrow c)) b ∧
              AreHomotopic (d ≫ overcategoryArrow (SSet.const I)) b := by
  intro S X R D
  let : X.Quasicategory := quasicategory_stdSimplex 1
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  obtain ⟨c₀, -, hc₀⟩ := exists_fixedUnpointedClassifier_parameterizedPresheafDiagonalArrow hq
  obtain ⟨hg, c, hC, -, hLim, hComp⟩ := hc₀ R
  obtain ⟨b, d, -, -, hab, hdb⟩ := exists_parameterizedCompactCommaPresheafDiagramSlice hComp
  exact ⟨χ, J, q, hq, c₀, hg, c, hC, hLim, b, d, hab, hdb⟩
