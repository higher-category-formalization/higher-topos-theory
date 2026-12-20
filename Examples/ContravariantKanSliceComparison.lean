module

import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter3.ContravariantKanSliceComparison
import HigherToposTheory.Chapter4.SingularGroupoidCompletion

open CategoryTheory HigherToposTheory HomotopicalAlgebra Limits SSet
open scoped Simplicial

universe u

namespace ContravariantKanSliceComparisonExamples

private abbrev Two : SSet.{0} := (SimplicialObject.const Type).obj Bool

private abbrev atTrue : (Δ[1] : SSet.{0}) ⟶ Two := SSet.const true

private def firstHornOverTrue :
    Over.mk ((horn 1 (0 : Fin 2)).ι ≫ atTrue) ⟶ Over.mk atTrue :=
  Over.homMk (horn 1 (0 : Fin 2)).ι rfl

-- The Kan base has two distinct vertices. The Kan weak equivalence given by this
-- horn, over the true vertex, is a contravariant weak equivalence on the same arrow.
example : ¬ Nonempty (IsTerminal Two) ∧ contravariantHEquivalences Two firstHornOverTrue := by
  constructor
  · rintro ⟨h⟩
    have hconst := h.hom_ext (SSet.const true : (Δ[0] : SSet.{0}) ⟶ Two) (SSet.const false)
    have hv := congrArg (fun k : (Δ[0] : SSet.{0}) ⟶ Two ↦ SSet.yonedaEquiv k) hconst
    exact Bool.noConfusion hv
  · let : Two.KanComplex := kanComplex_const Bool
    obtain ⟨M, _, _, hW, _, _, eqW, _, _, _⟩ := exists_contravariantKanSliceQuillenEquivalence Two
    let := M
    rw [← hW, eqW, kanQuillenSlice_weakEquivalences]
    exact simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions.horn_ι 0)

private abbrev Interval := (Δ[1] : SSet.{u})

private def lastHornOverInterval :
    Over.mk ((horn 1 (1 : Fin 2)).ι ≫ 𝟙 Interval.{u}) ⟶ Over.mk (𝟙 Interval.{u}) :=
  Over.homMk (horn 1 (1 : Fin 2)).ι rfl

-- The identity left adjoint takes a right horn over a non-Kan base to a
-- trivial Kan–Quillen slice cofibration.
example : ¬ Interval.{u}.KanComplex ∧
    (@trivialCofibrations (Over Interval.{u}) _
      (kanQuillenSliceModel Interval.{u}).categoryWithCofibrations
      (kanQuillenSliceModel Interval.{u}).categoryWithWeakEquivalences) lastHornOverInterval := by
  refine ⟨not_kanComplex_stdSimplex_one, ?_⟩
  obtain ⟨M, hC, hW, _, h⟩ := exists_contravariantKanSliceQuillenAdjunction Interval.{u}
  let := M
  have hi : trivialCofibrations (Over Interval.{u}) lastHornOverInterval := by
    rw [trivialCofibrations, hC, hW]
    exact contravariantCofibrations_inf_contravariantHEquivalences_of_isRightAnodyne _
      (fun _ _ _ p ↦ p 0 1 (by decide))
  exact @IsQuillenAdjunction.map_trivialCofibration _ _ _ _ M (kanQuillenSliceModel Interval.{u})
    _ _ _ h _ _ lastHornOverInterval hi

end ContravariantKanSliceComparisonExamples
