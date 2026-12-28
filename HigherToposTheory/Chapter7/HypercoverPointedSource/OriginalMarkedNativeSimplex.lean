module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedSliceSimplexReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictMarkedSourceIndex

/-! Read the chosen marked simplex in the original coherent nerve.
Unlifting and reversing its free faces retains every actual simplex. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero
open HoyoisLocalizedComparison HypercoverIndex CoherentHypercoverIndex
attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C} (a : Index (ObjectClass.split J X))

private abbrev N := SimplicialNerve (KanIndex (ObjectClass.split J X))

private def nativeMarkedSimplex (n : ℕ) (x : (coherentMarkedSlice a) _⦋n⦌) :
    (N (J := J) (X := X)) _⦋n + 1⦌ :=
  SSet.opObjEquiv (SSet.yonedaEquiv (markedSliceSimplexChart (originalLiftedStage a) n x).val).down

theorem nativeMarkedSimplex_injective (n : ℕ) : Function.Injective (nativeMarkedSimplex a n) := by
  intro x y h
  apply (markedSliceSimplexChart (originalLiftedStage a) n).injective
  apply Subtype.ext
  apply SSet.yonedaEquiv.injective
  exact ULift.down_injective (SSet.opObjEquiv.injective h)

theorem nativeMarkedSimplex_face {n : ℕ} (i : Fin (n + 2)) (x : (coherentMarkedSlice a) _⦋n + 1⦌) :
    nativeMarkedSimplex a n ((coherentMarkedSlice a).δ i x) =
      (N (J := J) (X := X)).δ i.succ.rev (nativeMarkedSimplex a (n + 1) x) := by
  unfold nativeMarkedSimplex
  rw [markedSliceSimplexChart_face, stdSimplex.yonedaEquiv_δ_comp]
  change SSet.opObjEquiv ((N (J := J) (X := X)).op.δ i.succ _) = _
  rw [δ_opObjEquiv, Fin.rev_rev]

end
end HigherToposTheory.HoyoisEquivalenceRecognition
