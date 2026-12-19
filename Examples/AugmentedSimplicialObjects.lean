module

import HigherToposTheory.Chapter6.AugmentedSimplicialObjects

/-! A walking-arrow augmentation with different degree-zero and augmentation vertices. -/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

private abbrev WalkingArrow := ULift.{0} (Fin 2)

private def zeroVertex : WalkingArrow := ULift.up 0

private def oneVertex : WalkingArrow := ULift.up 1

private def arrowAugmentationFunctor : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ ⥤ WalkingArrow :=
  AsSmall.down.op ⋙ (WithInitial.opEquiv SimplexCategory).functor ⋙
    WithTerminal.lift (Z := oneVertex) ((Functor.const _).obj zeroVertex)
      (fun _ ↦ homOfLE (show zeroVertex ≤ oneVertex by decide)) (fun _ _ _ ↦ Subsingleton.elim _ _)

private def arrowAugmentation : AugmentedSimplicialObjectIn (nerve WalkingArrow) :=
  nerveMap arrowAugmentationFunctor

example : (simplicialObjectCategory (nerve WalkingArrow)).Quasicategory := inferInstance

example : (augmentedSimplicialObjectCategory (nerve WalkingArrow)).Quasicategory := inferInstance

private def degreeZeroIndex : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ :=
  op ((AsSmall.up (C := AugmentedSimplexCategory)).obj (WithInitial.of ⦋0⦌))

private def emptyOrdinalIndex : (AsSmall.{0} AugmentedSimplexCategory)ᵒᵖ :=
  op ((AsSmall.up (C := AugmentedSimplexCategory)).obj WithInitial.star)

example : arrowAugmentation.forget.degree 0 = SSet.const (nerveVertex zeroVertex) := by
  rw [AugmentedSimplicialObjectIn.forget_degree]
  exact SSet.const_comp (nerveVertex degreeZeroIndex) arrowAugmentation

example : arrowAugmentation.augmentationVertex = SSet.const (nerveVertex oneVertex) :=
  SSet.const_comp (nerveVertex emptyOrdinalIndex) arrowAugmentation

private def degreeZeroToAugmentation : degreeZeroIndex ⟶ emptyOrdinalIndex :=
  (AsSmall.up (C := AugmentedSimplexCategory)).op.map (WithInitial.homTo ⦋0⦌).op

private def degreeZeroAugmentationSimplex : (augmentedSimplicialObjectIndex.{0}) _⦋1⦌ :=
  ComposableArrows.mk₁ degreeZeroToAugmentation

example : SSet.yonedaEquiv.symm degreeZeroAugmentationSimplex ≫
    arrowAugmentation = (stdSimplex.isoNerve.{0} 1).hom := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  refine CategoryTheory.Functor.ext ?_ (fun _ _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

end HigherToposTheory
