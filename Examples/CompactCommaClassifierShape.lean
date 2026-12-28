module

import HigherToposTheory.Chapter7.ParameterizedCompactCommaUnpointedClassifier
import HigherToposTheory.Chapter7.CompactCommaClassifierShape
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The actual moving compact comma has one small unpointed classifier. The joint arrow over an independent
moving presheaf parameter has its original square limits and agrees with the
pullback of that same unpointed classifier. -/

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
            AreHomotopic ((ι₁ ≫ (β_ X (Δ[1] : SSet.{1})).hom) ≫
                parameterizedCompactCommaPresheafDiagramArrow c)
              (SSet.const ((functorSimplicialSetVertexEquiv _ _).symm
                (compactCommaPresheafClassifierDiagram c₀))) := by
  intro S X R D
  let : X.Quasicategory := quasicategory_stdSimplex 1
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  obtain ⟨c₀, -, hc₀⟩ := exists_fixedUnpointedClassifier_parameterizedPresheafDiagonalArrow hq
  obtain ⟨hg, c, hC, -, hLim, hComp⟩ := hc₀ R
  exact ⟨χ, J, q, hq, c₀, hg, c, hC, hLim,
    areHomotopic_parameterizedCompactCommaPresheafDiagramArrow_target hComp⟩

example : InternalLeftFibration.initialVertex 2 ≫ compactCommaClassifierDegreeShape.{0} =
    compactCommaClassifierLastVertex 2 :=
  initialVertex_comp_compactCommaClassifierDegreeShape 2
