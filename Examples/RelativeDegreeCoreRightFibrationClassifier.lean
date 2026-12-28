module

import HigherToposTheory.Chapter7.RelativeDegreeCoreRightFibrationClassifier
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! The actual compact comma of the moving empty-to-point site and its original
pointed family have one small coherent classifier for the whole relative-core arrow. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.RelativeNerve
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1}).op
    let D := (AsSmall.{1} SimplexCategory)ᵒᵖ × Fin 2
    ∃ (χ : S ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S)
        (hq : ClassifiesLargeCocartesianFibration q χ),
      let R := q ≫ (stdSimplex.opIso ⦋1⦌).hom ≫ baseChange
      let p := pullback.snd pointedSpacesProjection R
      let g := opFunctor.map p
      ∃ hg : IsRightFibration g,
        let hT := isCartesianFibration_comp hg.isCartesianFibration hq.2.1
        let A := relativeDiagramDegreeCoresRightFibrationArrow
          ((isRightFibration_iff_rightFibrations _).1 hg) hq.2.1 hT
        ∃ c : S.op.op ⊗ nerve D ⟶ spaces.{0},
          ∀ d, let c' := lift (𝟙 S.op.op) (SSet.const (nerveEquiv.symm d)) ≫ c
               LeftFibrationCovariantZigzag (A.obj d) (Over.mk (pullback.snd pointedSpacesProjection c')) := by
  intro S D
  let : S.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : S.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨χ, J, q, _, hq, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_⟩
  intro R p g
  have hg : IsRightFibration g :=
    (isRightFibration_iff_rightFibrations _).2 ((leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
  have hOp : IsPullback (opFunctorCompOpFunctorIso.app _).hom (opFunctor.map g) p
      (opFunctorCompOpFunctorIso.app J).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  obtain ⟨c, -, hc⟩ := exists_smallCoherentCovariantClassifier_relativeDegreeCoreRightFibrationArrow hq.2 hg
    (hOp.paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection R))
  exact ⟨hg, c, hc⟩
