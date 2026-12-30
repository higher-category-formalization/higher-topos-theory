module

public import HigherToposTheory.Chapter6.TerminalShiftSimplicialObject
public import HigherToposTheory.Chapter6.CechDecalage
import all HigherToposTheory.Chapter6.CechShiftedSquares
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The augmentation square of a shifted simplicial object

The terminal shift of HTT 6.1.3.17 extends to the original augmentation.
Its square over the map from degree zero to the augmentation is the
degree-one square of HTT 6.1.2.11.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.AugmentedSimplicialObjectIn

set_option backward.isDefEq.respectTransparency false in
/-- The map on ordinary degrees of the augmented shift is the original
inclusion-induced transformation of HTT 6.1.3.17. -/
theorem decalageTransformation_restrict {C : SSet.{u}} (V : AugmentedSimplicialObjectIn C) :
    simplicialObjectAugmentationInclusion ≫ V.decalageTransformation =
      V.forget.terminalShiftTransformation := by
  apply uncurry_injective
  rw [decalageTransformation, SimplicialObjectIn.terminalShiftTransformation,
    forget_eq, uncurry_natural_left, uncurry_natural_left, uncurry_curry, uncurry_curry,
    simplicialObjectAugmentationInclusion_eq]
  let e := TerminalShift.indexIso.{u}
  let j := (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op
  change ((Δ[1] : SSet.{u}) ◁ (e.inv ≫ nerveMap j)) ≫ augmentedShiftArrow ≫ V =
    (Δ[1] ◁ e.inv) ≫ TerminalShift.arrow ≫ e.hom ≫ e.inv ≫ nerveMap j ≫ V
  rw [Iso.hom_inv_id_assoc, whiskerLeft_comp]
  let I := ULift.{u} (Fin 2)
  have hf : ((𝟭 I).prod j) ⋙ Functor.uncurry.obj augmentedShiftArrowCurried =
      Functor.uncurry.obj TerminalShift.arrowCurried ⋙ j := by
    apply Functor.hext
    · rintro ⟨⟨i⟩, a⟩
      fin_cases i <;> rfl
    · rintro ⟨⟨i⟩, a⟩ ⟨⟨k⟩, b⟩ ⟨f, g⟩
      fin_cases i <;> fin_cases k
      · rfl
      · rfl
      · exact ((show ¬ (1 : Fin 2) ≤ 0 by decide) (ULift.up_le.1 (leOfHom f))).elim
      · rfl
  have ha : ((Δ[1] : SSet.{u}) ◁ nerveMap j) ≫ augmentedShiftArrow =
      TerminalShift.arrow ≫ nerveMap j := by
    apply SSet.hom_ext
    rintro ⟨⟨n⟩⟩
    apply ConcreteCategory.hom_ext
    intro x
    let z := (stdSimplex.isoNerve.{u} 1).hom.app (op ⦋n⦌) x.1
    exact congrArg (z.prod' x.2 ⋙ ·) hf
  simpa only [Category.assoc] using congrArg (fun t ↦ (Δ[1] ◁ e.inv) ≫ t ≫ V) ha

set_option backward.isDefEq.respectTransparency false in
/-- The supplied shift square over the map from degree zero to the
augmentation is Cartesian exactly when the degree-one cone is a limit. -/
theorem isCartesianEdge_decalage_augmentation_iff {C : SSet.{u}} [C.Quasicategory]
    (V : AugmentedSimplicialObjectIn C) :
    IsCartesianEdge (arrowEndpoint C 1)
        (augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌))) ≫
          V.decalageTransformation) ↔
      IsLimitDiagram (augmentationPullbackSquare V) := by
  rw [CechShiftedSquares.isCartesianEdge_iff_isLimitDiagram_shiftCone,
    CechShiftedSquares.shiftConeFunctor_augmentation, augmentationPullbackSquare,
    augmentationPullbackSquareIndex, Category.assoc]

end HigherToposTheory.AugmentedSimplicialObjectIn
