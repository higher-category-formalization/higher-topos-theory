module

import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.Idempotents
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev K := simplicialRightCone spaces.{0}
private abbrev L := (SSet.uliftFunctor.{1, 0}).obj (Δ[0] : SSet.{0})

private instance : FunctorToTypes.Small.{0} L := fun d ↦ by
  change Small.{0} (ULift.{1} ((Δ[0] : SSet.{0}).obj d))
  infer_instance

private def cofinalPoint : L ⟶ K :=
  (uliftStdIso.{0, 1} ⦋0⦌).hom ≫ simplicialRightConePoint.app spaces.{0}

private theorem cofinal_cofinalPoint : IsCofinal cofinalPoint :=
  HigherToposTheory.IsCofinal.comp (isCofinal_of_isIso _) (isCofinal_of_isRightAnodyne (isRightAnodyne_simplicialRightConePoint _))

private theorem K_not_small : ¬ FunctorToTypes.Small.{0} K := by
  intro h
  let : Small.{0} (K _⦋0⦌) := h (op ⦋0⦌)
  let j : spaces.{0} ⟶ K := simplicialRightConeDiagram.app spaces.{0}
  have hj : Mono j := LeanFormalizations.Quasicategories.mono_inl _ _
  have hmono : Mono (j.app (op ⦋0⦌)) := (NatTrans.mono_iff_mono_app j).1 hj _
  exact not_small_spaces.{0} (small_of_injective ((mono_iff_injective _).1 hmono))

private def q : simplicialRightCone K ⟶ spaces.{0} := SSet.const (spaces.ofKan onePointSpace)

private abbrev P := Over.mk (pointedColimitDiagramProjection q)

-- The index contains all small spaces as vertices and is large, while its
-- cone point is a small cofinal presentation.
example : (¬ FunctorToTypes.Small.{0} K) ∧
    simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K)) ∧
    Nonempty (toKanHomotopyCategory.obj P.left ≅ toKanHomotopyCategory.obj (liftedColimitApex q)) := by
  have hq : IsColimitDiagram q :=
    isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_simplicialRightCone _) _
  have hp : leftFibrations P.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection _) leftFibrations_pointedSpacesProjection
  have hc : LeftFibrationCovariantZigzag P P := by
    apply LeftFibrationCovariantZigzag.of_vertexFibres (𝟙 P) hp hp
    intro v
    rw [(Over.pullback v).map_id, Over.id_left]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  let Q := Over.mk (pullback.snd pointedSpacesProjection q)
  have hQ : leftFibrations Q.hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection q) leftFibrations_pointedSpacesProjection
  have hclass : LeftFibrationCovariantZigzag Q Q := by
    apply LeftFibrationCovariantZigzag.of_vertexFibres (𝟙 Q) hQ hQ
    intro v
    rw [(Over.pullback v).map_id, Over.id_left]
    exact simplicialGeometricWeakEquivalences.of_isIso _
  exact ⟨K_not_small,
    ((classifiedLeftFibrationColimitConditions_tfae_of_small_cofinal cofinal_cofinalPoint q
      Q.hom hQ hclass).out 1 3).1 hq,
    nonempty_classifiedColimitApexTotalIso_of_small_cofinal cofinal_cofinalPoint q hq P hc⟩
