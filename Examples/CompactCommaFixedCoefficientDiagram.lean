module

import HigherToposTheory.Chapter7.CompactCommaFixedCoefficientDiagram
import HigherToposTheory.Chapter7.ParameterizedCompactCommaUnpointedClassifier
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The fixed classifier chosen for the moving compact comma can be lifted
through any fully faithful coefficient functor realizing its original degrees. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    let P := functorSimplicialSet S spaces.{0}
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ)
        (c₀ : S.op.op ⊗ nerve D ⟶ spaces.{0}),
      LeftFibrationCovariantZigzag
          (Over.mk (relativeNerveOverProjection (relativeDiagramDegreeCoresOverOpposite hq.2.1)))
          (Over.mk (pullback.snd pointedSpacesProjection c₀)) ∧
      ∀ (Y : SSet.{1}) [Y.Quasicategory] (R : Y ⟶ P), SimplicialMap.IsFullyFaithful R →
        ∀ (x : D → Y _⦋0⦌),
          (∀ d, LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hq.2.1).obj d)
            (Over.mk (pullback.snd pointedSpacesProjection
              ((opFunctorCompOpFunctorIso.app S).hom ≫
                functorSimplicialSetVertexEquiv S spaces.{0} (R.app (op ⦋0⦌) (x d)))))) →
          ∃ I : (simplexCategoryNerve.{1}).op ⟶ Y,
            AreHomotopic (I ≫ R) (compactCommaPresheafClassifierDiagram c₀) := by
  intro S D P
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, -, hq, -⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  obtain ⟨c₀, hc₀, -⟩ := exists_fixedUnpointedClassifier_parameterizedPresheafDiagonalArrow hq
  refine ⟨χ, J, q, hq, c₀, hc₀, ?_⟩
  intro Y hY R hR x hx
  exact exists_compactCommaFixedCoefficientDiagram hq.1 R hR hc₀ x hx
