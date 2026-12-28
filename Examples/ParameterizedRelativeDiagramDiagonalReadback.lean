module

import HigherToposTheory.Chapter7.ParameterizedRelativeDiagramDiagonalReadback
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The actual compact comma over the moving site preserves literal precomposition of
the independent, moving empty-to-point presheaf over the fixed index diagonal. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let X := (Δ[1] : SSet.{1})
    let R : X ⟶ functorSimplicialSet S.op spaces.{0} := curry (snd S.op X ≫ baseChange)
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let P := diagonal.obj (relativeDiagramCoreSimplicialProducts
        (opFunctor.map (pullback.snd pointedSpacesProjection (uncurry R))) hQ)
      let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hq.1)
      let e : D.op ⟶ J := opFunctor.map (relativeDiagramCoreDiagonalEvaluation hq.1) ≫
        (opFunctorCompOpFunctorIso.app J).hom
      ∃ (w : P.op ⟶ simplicialUndercategory (onePointSpaceVertex.{0})) (l : P.op ⟶ D.op ⊗ X),
        IsPullback w l pointedSpacesProjection (uncurry (R ≫ (pre (e ≫ q)).app spaces.{0})) := by
  intro S X R
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact ⟨χ, J, q, hq, exists_parameterizedRelativeCoreDiagonal_pointedReadback q hq.1 R⟩
