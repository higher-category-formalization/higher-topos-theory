module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import HigherToposTheory.Chapter6.SquareShapeCharts
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter5.AdjointColimitPreservation

/-!
HTT 6.3.5.13 (b″), p. 625. Terminal shift convention and base change
orientation from Keima Akasaka, Hub #4060 comment 8021263839.
The classifier has time first. Put the index first for the strict slice
square, then reverse both axes. The whole map is retained, including the
two triangles on the common diagonal.
-/

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial
universe u v

namespace HigherToposTheory.ShiftSection
open PointwiseKanExtension BicartesianDualClassification
noncomputable section

private def reverseShift {C : SSet.{v}} (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C.op) :
    (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C :=
  squareOpIso.inv ≫ opFunctor.map ((β_ _ _).hom ≫ s) ≫
    (opFunctorCompOpFunctorIso.app C).hom

private def reverseLeg {C : SSet.{v}} (a : Δ[1] ⟶ C.op) : Δ[1] ⟶ C :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map a ≫ (opFunctorCompOpFunctorIso.app C).hom

private theorem reverseSides {C : SSet.{v}} (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C.op) :
    SSet.ι₀ ≫ reverseShift s = reverseLeg (leftCylinderEndpoint 1 Δ[1] ≫ s) ∧
    leftCylinderEndpoint 0 Δ[1] ≫ reverseShift s = reverseLeg (SSet.ι₁ ≫ s) ∧
    leftCylinderEndpoint 1 Δ[1] ≫ reverseShift s = reverseLeg (SSet.ι₀ ≫ s) ∧
    SSet.ι₁ ≫ reverseShift s = reverseLeg (leftCylinderEndpoint 0 Δ[1] ≫ s) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [reverseShift, reverseLeg, Functor.map_comp, ← Category.assoc] <;>
    exact congrArg (· ≫ (opFunctorCompOpFunctorIso.app C).hom)
      (congrArg (· ≫ opFunctor.map s) (SSet.yonedaEquiv.injective rfl))

private theorem reversePushout {C : SSet.{v}} [C.Quasicategory]
    (s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C.op) (hs : IsPullbackSquare s) :
    IsPushoutSquare (reverseShift s) := by
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let d : C.op.op ≅ C := opFunctorCompOpFunctorIso.app C
  have h := (isPullbackSquare_iff_isPushoutSquare_op _).1 ((isPullbackSquare_swap s).2 hs)
  have hi : SimplicialMap.IsCategoricalEquivalence d.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  unfold IsPushoutSquare at h ⊢
  simpa only [reverseShift, d, Category.assoc] using
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hi _).2 h

variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) (e : Δ[1] ⟶ Base.{u + 2})

private abbrev shiftOpSquare : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}).op :=
  square e ≫ X ≫ rTopEt.ι ≫ rTopToLTopOp

/-- The exact hypothesis of EtaleShiftComparison, for an arbitrary index edge. -/
private theorem shiftPushout
    (he : IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι)))) :
    IsPushoutSquare (reverseShift (shiftOpSquare X e)) := by
  let : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  let : (LTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  apply reversePushout
  rw [arrowCoherentSquare_eq, ← Category.assoc, ← horn22LeftConeIsoSquare_hom_eq,
    uncurry_natural_left, uncurry_curry] at he
  have h := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    isCategoricalEquivalence_rTopToLTopOp _).2 he
  change IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ Δ[1] ◁ e ≫ β₀ ≫ X ≫
    rTopEt.ι) ≫ rTopToLTopOp) at h
  simpa only [IsPullbackSquare, shiftOpSquare, square, Category.assoc] using h

/-- Forgetting to Cat∞ gives the reversed classifier square on the nose.
In particular restricting along either Δ² gives its original coherence. -/
private theorem shiftPushout_classifier :
    reverseShift (shiftOpSquare X e) ≫ LTop.ι =
      reverseShift (C := catInfinity.{u + 1})
        (square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv) := by
  have h : square e ≫ inverseImages X ≫ catInfinity.oppositeIso.inv =
      shiftOpSquare X e ≫ opFunctor.map LTop.ι := by
    change square e ≫ (X ≫ rTopEt.ι ≫ rTopToLTopOp ≫ opFunctor.map LTop.ι ≫
      catInfinity.oppositeIso.hom) ≫ catInfinity.oppositeIso.inv = _
    simp only [shiftOpSquare, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [h]
  simp only [reverseShift, Functor.map_comp, Category.assoc,
    (show opFunctor.map (opFunctor.map LTop.ι) ≫ (opFunctorCompOpFunctorIso.app largeCatInfinity).hom =
      (opFunctorCompOpFunctorIso.app (LTop.{u} : SSet.{u + 2})).hom ≫ LTop.ι from
        opFunctorCompOpFunctorIso.hom.naturality LTop.ι)]

/-- In the order of lTopSquare these are α*, bₘ*, bₙ*, (Tα)*.
The two time edges use the target and source of e respectively. -/
private theorem shiftPushout_sides :
    let F := X ≫ rTopEt.ι ≫ rTopToLTopOp
    let s := reverseShift (shiftOpSquare X e)
    SSet.ι₀ ≫ s = reverseLeg (e ≫ F) ∧
    leftCylinderEndpoint 0 Δ[1] ≫ s = reverseLeg (SSet.ι₁ ≫ square e ≫ F) ∧
    leftCylinderEndpoint 1 Δ[1] ≫ s = reverseLeg (SSet.ι₀ ≫ square e ≫ F) ∧
    SSet.ι₁ ≫ s = reverseLeg ((e ≫ shift) ≫ F) := by
  intro F s
  have hr (i : Fin 2) :
      leftCylinderEndpoint i Δ[1] ≫ square e = e ≫ leftCylinderEndpoint i Base ≫ β₀ := by
    unfold square
    rw [← Category.assoc, ← Category.assoc e]
    congr 1
  obtain ⟨a, b, c, d⟩ := reverseSides (shiftOpSquare X e)
  refine ⟨a.trans ?_, b, c, d.trans ?_⟩
  · rw [shiftOpSquare, ← Category.assoc, hr, target, Category.comp_id]
  · rw [shiftOpSquare, ← Category.assoc, hr, source]

/-- Apply the Cartesian part of 6.1.3.17 exactly as in groupoidShift. -/
private theorem groupoidShiftPushout (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι)) :
    IsPushoutSquare (reverseShift (shiftOpSquare X e)) := by
  apply shiftPushout
  rw [overDiagram]
  exact (isCartesianTransformation_terminalShift_rTopEt hX).1 e

end
end HigherToposTheory.ShiftSection
