module

import HigherToposTheory.Chapter6.EtaleGroupoidRealization.ActualCylinder
import HigherToposTheory.Chapter6.EtaleSmallColimitsAssembly
import all Examples.EtaleCoequalizerGroupoidReduction

/-! # Étale realization for the two distinct coproduct inclusions (HTT 6.3.5.13) -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.AugmentedParallelPair
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleGroupoidResolution
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples.EtaleCoequalizerGroupoidReduction

/-- The parallel legs are distinct even in the homotopy category.
Apply the groupoid case to the resolution of their simplicial replacement,
then transport the result back to the original coequalizer arrow. -/
theorem movingPair_etaleAugmentation (inp : EtaleSheafInputs.{0}) :
    ∃ (q : simplicialJoin (nerve (Discrete (ULift.{2} Bool))) (Δ[0] : SSet.{2}) ⟶
          (rTopEt.{0} : SSet.{2}))
      (l r : (rTop.{0} : SSet.{2}).Edge spacesVertex.1 (colimitConeApex q).1),
      homMk l ≠ homMk r ∧
      Subcomplex.range (parallelPairDiagram l r) ≤ rTopEt.{0} ∧
      ∃ U : AugmentedParallelPair.index.{2} ⟶ (rTop.{0} : SSet.{2}),
        IsCoequalizerDiagram U ∧
        nerveMap positiveInclusion.{2} ≫ U = parallelPairDiagram l r ∧
        SSet.yonedaEquiv (augmentationIndex.{2} ≫ U) ∈ rTopEt.{0}.obj (op ⦋1⦌) := by
  obtain ⟨q, l, r, hne, hD, _, U, hU, hb, ⟨X, V, hV, hh⟩, _⟩ :=
    movingEtaleParallelPair_coequalizerReduction
  obtain ⟨R⟩ := EtaleSmallColimitsAssembly.nonempty_etaleGroupoidResolution_of_inputs inp X V hV
  refine ⟨q, l, r, hne, hD, U, hU, hb, (edge_mem_rTopEt_iff_of_areHomotopic hh).2 ?_⟩
  exact (etaleRealizationLeg_iff_of_etaleGroupoidResolution R).2
    (ShiftSection.actualGroupoidLeg R.target R.realization R.isGroupoid R.isRealization)

end HigherToposTheory.Examples.EtaleCoequalizerGroupoidReduction
