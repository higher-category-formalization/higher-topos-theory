module

import HigherToposTheory.Chapter7.CoherentCovariantDiagramClassifier
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! Classify the actual pointed total over the moving site and the separate nonconstant
presheaf parameter, retaining all the degree values of the same total. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S.op spaces.{0} := curry (snd S.op X ≫ baseChange)
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ
    let U := SSet.uliftFunctor.{2, 1}
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection (q ▷ X) (uncurry R) hQ
      let A := relativeDiagramDegreeCoresOverOpposite hp
      ∃ g : U.obj ((S.op ⊗ X).op.op ⊗ nerve D) ⟶ spaces.{1},
        ∀ d : D, LeftFibrationCovariantZigzag (Over.mk (U.map (A.obj d).hom))
          (Over.mk (pullback.snd pointedSpacesProjection
            (U.map (lift (𝟙 ((S.op ⊗ X).op.op)) (SSet.const (nerveEquiv.symm d))) ≫ g))) := by
  intro S X R D U
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, exists_coherentCovariantClassifier_parameterizedPresheafDiagonal q hq.1 R⟩
