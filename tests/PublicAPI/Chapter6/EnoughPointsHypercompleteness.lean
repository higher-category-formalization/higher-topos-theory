module

import HigherToposTheory

-- EnoughPointsHypercompleteness (HTT Remark 6.5.4.7 & Deligne completeness)
example : List Lean.Name :=
  [``HigherToposTheory.EnoughPointsHypercompleteness.HasFiniteCovers,
    ``HigherToposTheory.EnoughPointsHypercompleteness.hasFiniteCovers_coherentTopology,
    ``HigherToposTheory.EnoughPointsHypercompleteness.deligneSeparatingPoint,
    ``HigherToposTheory.EnoughPointsHypercompleteness.deligneSeparatingElement,
    ``HigherToposTheory.EnoughPointsHypercompleteness.deligneSeparatingElement_notMem_image,
    ``HigherToposTheory.EnoughPointsHypercompleteness.deligneConservativeFamily,
    ``HigherToposTheory.EnoughPointsHypercompleteness.small_deligneConservativeFamily,
    ``HigherToposTheory.EnoughPointsHypercompleteness.isConservativeFamilyOfPoints_deligneConservativeFamily,
    ``HigherToposTheory.EnoughPointsHypercompleteness.hasEnoughPoints_of_hasFiniteCovers,
    ``HigherToposTheory.EnoughPointsHypercompleteness.hasEnoughPoints_coherentTopology,
    ``HigherToposTheory.EnoughPointsHypercompleteness.compactOpenTopology,
    ``HigherToposTheory.EnoughPointsHypercompleteness.hasFiniteCovers_compactOpenTopology,
    ``HigherToposTheory.EnoughPointsHypercompleteness.hasEnoughPoints_compactOpenTopology,
    ``HigherToposTheory.EnoughPointsHypercompleteness.quasiSeparatedSpace_ulift,
    ``HigherToposTheory.EnoughPointsHypercompleteness.prespectralSpace_ulift,
    ``HigherToposTheory.EnoughPointsHypercompleteness.deligneFailure_coherentSpace_sequences]
