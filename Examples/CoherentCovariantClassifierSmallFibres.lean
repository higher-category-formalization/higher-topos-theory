module

import HigherToposTheory.Chapter7.CoherentCovariantClassifierSmallFibres
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The moving empty-to-point compact comma carries one classifier in the smaller
spaces universe across the entire site and every standard simplex degree. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let p := pullback.snd (compactArrowPointCommaBase spaces.{0} F) baseChange
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    ∃ (χ : S.op ⟶ catInfinity.{0}) (hp : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ)),
      ∃ c : S.op ⊗ nerve D ⟶ spaces.{0}, ∀ d,
        let c' := lift (𝟙 S.op) (SSet.const (nerveEquiv.symm d)) ≫ c
        LeftFibrationCovariantZigzag ((relativeDiagramDegreeCoresOverOpposite hp.1).obj d)
          (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro S p D
  let : S.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨χ, _J, _q, hp, _, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, hp, exists_smallCoherentCovariantClassifier_relativeDiagramDegreeCores_of_classified hp⟩
