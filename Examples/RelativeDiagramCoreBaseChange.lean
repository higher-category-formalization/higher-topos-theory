module

import HigherToposTheory.Chapter7.RelativeDiagramCoreBaseChange
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all HigherToposTheory.Chapter2.ProductSimplexTests
import all Examples.CompactArrowPointComma

/-! For the actual compact comma on the moving site, adding a separate walking-arrow
parameter gives a product of the fixed diagonal and that parameter, over both original maps. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.BisimplicialDiagonal
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let X := (Δ[1] : SSet.{1})
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op)
        (hq : ClassifiesLargeCocartesianFibration q χ)
        (hQX : IsCartesianFibration (opFunctor.map q ▷ X)),
      let hQ : IsCartesianFibration (opFunctor.map q) := hq.1
      let D := diagonal.obj (relativeDiagramCoreSimplicialDiagram hQ)
      let DX := diagonal.obj (relativeDiagramCoreSimplicialDiagram hQX)
      ∃ i : DX ≅ D ⊗ X,
        i.hom ≫ (relativeDiagramCoreDiagonalProjection hQ ▷ X) = relativeDiagramCoreDiagonalProjection hQX ∧
          i.hom ≫ (relativeDiagramCoreDiagonalEvaluation hQ ▷ X) = relativeDiagramCoreDiagonalEvaluation hQX := by
  intro S X
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  let hQ : IsCartesianFibration (opFunctor.map q) := hq.1
  let hQX := isCartesianFibration_of_isPullback (isPullback_whiskerRight_fst (T := X) (opFunctor.map q)).flip hQ
  exact ⟨χ, J, q, hq, hQX, exists_relativeDiagramCoreDiagonal_parameterProduct hQ X hQX⟩
