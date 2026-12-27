module

import HigherToposTheory.Chapter7.RelativeDiagramDiagonalProduct
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import LeanFormalizations.Quasicategories.FibrationDuality
import all Examples.CompactArrowPointComma

/-! Diagonal evaluation preserves the whole pointed pullback for the original compact
comma over the moving site and its independent empty-to-point presheaf parameter. -/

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
      let b := uncurry R
      let Q := q ▷ X
      let hQ := isCocartesianFibration_parameterizedPresheafIndex q hq.1 X
      let p := opFunctor.map (pullback.snd pointedSpacesProjection b)
      let g := opFunctor.map (pullback.snd pointedSpacesProjection (Q ≫ b))
      ∃ (a : diagonal.obj (relativeDiagramCoreSimplicialProducts p hQ) ⟶ _)
        (e : diagonal.obj (relativeDiagramCoreSimplicialProducts p hQ) ⟶
          diagonal.obj (relativeDiagramCoreSimplicialDiagram hQ)),
        IsPullback a e g (relativeDiagramCoreDiagonalEvaluation hQ) ∧
          ∀ n, e.app n = (pullback.snd p
            (relativeDiagramCoreBase (opFunctor.map Q) (stdSimplex.obj n.unop))).app n := by
  intro S X R
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro b Q hQ p g
  let : opFunctor.{1}.IsEquivalence := opEquivalence.isEquivalence_functor
  have hPull := (isPullback_pointedPresheafDiagonalTotalMap Q b).map opFunctor
  have hRight : rightFibrations p :=
    (leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)
  let hp := isCartesianFibration_pointedPresheafDiagonalRelativeProjection Q b hQ
  exact ⟨relativeDiagramCoreProductDiagonalEvaluation hPull hRight hQ hp,
    exists_isPullback_relativeDiagramCoreProductDiagonalEvaluation hPull hRight hQ hp⟩
