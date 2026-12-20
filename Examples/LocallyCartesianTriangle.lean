module

import HigherToposTheory.Chapter2.LocallyCartesianTriangle
import HigherToposTheory.Chapter2.CartesianCriterionCounterexample

/-!
The projection with fiber the walking arrow gives an invertible comparison
over the full two-simplex. The finite poset example of HTT Remark 2.4.2.12
has a genuinely noninvertible comparison.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.IntervalCorrespondence SSet
open scoped Simplicial

private abbrev Base := ULift.{0} (Fin 3)

private def project : (Fin 2 × Base) →o Base := ⟨Prod.snd, fun _ _ h ↦ h.2⟩

private local instance : SmallCategory (Fin 2 × Base) := Preorder.smallCategory _

private theorem project_cartesian : IsCartesianFibration (nerveMap project.monotone.functor) := by
  apply (isCartesianFibration_nerveMap_iff_isFibered _).2
  apply isFibered_orderHom_of_exists_greatest
  intro y k h
  exact ⟨(y.1, k), ⟨le_rfl, h⟩, rfl, fun _ hx hk ↦ ⟨hx.1, hk⟩⟩

example :
    let p := nerveMap project.monotone.functor
    let σ := (stdSimplex.isoNerve.{0} 2).hom
    ∃ (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
      (H : TriangleEdgeTransport p σ 1) (T : ShortTransportTriangle F G)
      (A : TransportComparison T H), A.IsEquivalence := by
  let σ : (Δ[2] : SSet.{0}) ⟶ nerve Base := (stdSimplex.isoNerve.{0} 2).hom
  have hp := project_cartesian.isLocallyCartesianFibration
  obtain ⟨F⟩ := TriangleEdgeTransport.nonempty hp σ 2
  obtain ⟨G⟩ := TriangleEdgeTransport.nonempty hp σ 0
  obtain ⟨H⟩ := TriangleEdgeTransport.nonempty hp σ 1
  obtain ⟨T, ⟨A⟩⟩ := TransportComparison.exists_transportComparison hp F G H
  exact ⟨F, G, H, T, A, (isCartesianFibration_iff_transportComparisons hp).1 project_cartesian σ F G H T A⟩

example :
    ∃ (X S : SSet.{0}) (p : X ⟶ S) (_ : IsLocallyCartesianFibration p)
      (σ : (Δ[2] : SSet.{0}) ⟶ S)
      (F : TriangleEdgeTransport p σ 2) (G : TriangleEdgeTransport p σ 0)
      (H : TriangleEdgeTransport p σ 1) (T : ShortTransportTriangle F G)
      (A : TransportComparison T H), ¬ A.IsEquivalence := by
  obtain ⟨X, S, _, _, _, p, _, _, _, _, _, _, hp, hnc⟩ :=
    exists_cartesianFibration_counterexample_of_fiberwise
  have h := mt (isCartesianFibration_iff_transportComparisons hp).2 hnc
  push Not at h
  obtain ⟨σ, F, G, H, T, A, hA⟩ := h
  exact ⟨X, S, p, hp, σ, F, G, H, T, A, hA⟩
