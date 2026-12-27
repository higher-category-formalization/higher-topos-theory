module

import HigherToposTheory.Chapter7.RelativeDiagramCoreSmallFibres
import HigherToposTheory.Chapter7.CompactCommaSiteIndex
import all Examples.CompactArrowPointComma

/-! At either vertex of the moving empty-to-point site, the actual compact
comma's walking-arrow core and the actual pointed family have small strict fibres. -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let p := pullback.snd (compactArrowPointCommaBase spaces.{0} F) baseChange
    ∀ b : Δ[0] ⟶ S,
      IsEssentiallySmallSpace.{0} (pullback (relativeDiagramCoreBase p (Δ[1] : SSet.{1})) b) := by
  intro S p b
  let : S.Quasicategory := quasicategory_stdSimplex 1
  obtain ⟨χ, _J, _q, hp, _, _⟩ :=
    exists_compactArrowPointComma_oppositeSiteIndex isInfinityTopos_spaces F baseChange
  exact isEssentiallySmallSpace_relativeDiagramCoreDegreeFiber_of_classified hp 1 b

set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let p := pullback.snd pointedSpacesProjection baseChange
    let g := opFunctor.map p
    ∀ x : S.op _⦋0⦌,
      IsEssentiallySmallSpace.{0} (pullback g (SSet.const x : Δ[0] ⟶ S.op)) := by
  intro S p g x
  have hg : IsRightFibration g :=
    (isRightFibration_iff_rightFibrations _).2 ((leftFibrations_iff_op_rightFibrations _).1
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection))
  have hOp : IsPullback (opFunctorCompOpFunctorIso.app _).hom (opFunctor.map g) p
      (opFunctorCompOpFunctorIso.app S).hom :=
    IsPullback.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  exact isEssentiallySmallSpace_strictFiber_of_pointedClassifiedRightFibration hg
    (hOp.paste_horiz (IsPullback.of_hasPullback pointedSpacesProjection baseChange)) x
