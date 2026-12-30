module

import HigherToposTheory.Chapter7.ParameterizedPresheafDiagonalRelativeCores
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The original moving compact comma and a family varying along the empty-to-point
parameter edge give an equivalence over their entire product in degree two. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S.op spaces.{0} :=
      curry (snd S.op X ≫ baseChange)
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      uncurry (R ≫ (pre q).app spaces.{0}) = (q ▷ X) ≫ uncurry R ∧
      HasSimplicialHomotopyInverseOver
        ((parameterizedPresheafDiagonalRelativeCoresComparison q hq.1 R).app (op (Δ[2] : SSet.{1}))) := by
  intro S X R
  let : S.Quasicategory := quasicategory_stdSimplex 1
  let : S.op.Quasicategory := HigherToposTheory.quasicategory_op
  let : X.Quasicategory := quasicategory_stdSimplex 1
  let : (S.op ⊗ X).Quasicategory := quasicategory_of_innerFibration (snd S.op X)
  let : (S.op ⊗ X).op.Quasicategory := HigherToposTheory.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, uncurry_parameterizedPresheafDiagonal q R,
    hasSimplicialHomotopyInverseOver_parameterizedPresheafDiagonal q hq.1 R 2⟩
