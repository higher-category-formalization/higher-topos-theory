module

import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter5.PresheafSlices
import all Examples.GeometricMorphismHomotopyDimension
import all Examples.OriginalArrowPushoutMoving

/-!
HTT Proposition 6.1.3.10 in the ∞-topos `spaces`. The supplied pushout square in `Fun(Δ¹, spaces)`
collapses the walking isomorphism to a point along its horizontal legs, and its vertical legs are
identities. Its incoming legs are Cartesian transformations, so its outgoing legs are as well.

The second example uses a larger ambient universe: presheaves on `Δ¹`, regarded in `SSet.{2}`
through `PresheafAmbient.presheaves.{0, 2}`, form an ∞-topos `IsInfinityTopos.{0, 2}`, and
Proposition 6.1.3.10 applies to it.
-/

open CategoryTheory SSet HigherToposTheory OriginalArrowSquare
open HigherToposTheoryExamples.GeometricMorphismHomotopyDimension (isInfinityTopos_of_iso)
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

universe u

noncomputable section

private local instance : (Δ[0] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 0

/-- In the ambient universe `u + 1`, clause (1) of HTT Proposition 6.1.3.10 is the existing
`IsInfinityTopos.hasSmallUniversalColimits`; `hasSmallUniversalColimits_anyUniverse` extends it to
every ambient universe `max (u + 1) v`. -/
example {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) :
    hX.hasSmallUniversalColimits_anyUniverse = hX.hasSmallUniversalColimits :=
  rfl

private theorem spacesTopos : IsInfinityTopos.{0, 1} spaces.{0} :=
  isInfinityTopos_of_iso presheaves.pointIso

example :
    IsPushoutSquare s ∧ IsCartesianTransformation (arrowSquareHorizontal 1 ≫ s) ∧
      IsCartesianTransformation (arrowSquareVertical 1 ≫ s) ∧ ¬ Mono (H.map squareNorth).left ∧
      HasSmallUniversalColimits.{1, 0} spaces.{0} := by
  have hp : IsCartesianFibration (arrowEndpoint spaces.{0} 1) :=
    (spacesTopos.hasSmallUniversalColimits_anyUniverse (Δ[0] : SSet.{1})).1
  have hN' : Cartesian (horizontal 0 ≫ s) := moving_cartesian false 0
  have hW' : Cartesian (vertical 0 ≫ s) := moving_cartesian true 0
  have hN : IsCartesianTransformation (arrowSquareHorizontal 0 ≫ s) := by
    rw [isCartesianTransformation_edge_iff hp, arrowSquareHorizontal_eq]
    exact hN'
  have hW : IsCartesianTransformation (arrowSquareVertical 0 ≫ s) := by
    rw [isCartesianTransformation_edge_iff hp, arrowSquareVertical_eq]
    exact hW'
  obtain ⟨hS, hE⟩ :=
    spacesTopos.isCartesianTransformation_of_pushoutSquare s moving_isPushout hN hW
  exact ⟨moving_isPushout, hS, hE, north_not_mono,
    spacesTopos.hasSmallUniversalColimits_anyUniverse⟩

private theorem adjunction_of_iso' {X Y : SSet.{u}} [Y.Quasicategory] (e : X ≅ Y) :
    IsQuasicategoryLeftAdjoint e.hom e.inv := by
  let : InnerFibration e.hom := (isCartesianFibration_of_isIso e.hom).innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration e.hom
  exact isQuasicategoryLeftAdjoint_section_trivial
    (trivialKanFibrations.of_isIso e.inv) e.hom e.hom_inv_id

private theorem leftExact_of_iso' {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) [IsIso f] : IsLeftExact f := by
  let : X.op.Quasicategory := quasicategory_op
  let : Y.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2
    (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f))

private local instance : (Δ[1] : SSet.{0}).Quasicategory := quasicategory_stdSimplex 1

/-- Presheaves on `Δ¹` in the ambient universe `2` form an ∞-topos. -/
private theorem presheavesTopos₂ :
    IsInfinityTopos.{0, 2} (PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})) := by
  let P := PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})
  let e : P ≅ P := Iso.refl P
  refine ⟨Δ[1], inferInstance, e.hom, e.inv, adjunction_of_iso' e, ?_,
    leftExact_of_iso' e.hom, Cardinal.aleph0, ?_⟩
  · exact ((SimplicialFunctor.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv)).1
  · rw [e.hom_inv_id]
    refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K _ _ d
      exact admitsSmallColimits_presheaves.{0, 2} (Δ[1] : SSet.{0}) d
    · intro K _ _ c hc
      exact (congrArg (IsColimitDiagram (K := K)) (Category.comp_id c)).mpr hc

example :
    HasSmallUniversalColimits.{2, 0} (PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})) ∧
      HasCartesianArrowPushouts (PresheafAmbient.presheaves.{0, 2} (Δ[1] : SSet.{0})) :=
  presheavesTopos₂.universalColimits_and_cartesianArrowPushouts
