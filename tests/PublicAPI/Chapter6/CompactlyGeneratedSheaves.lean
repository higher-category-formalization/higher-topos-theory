module

import HigherToposTheory

open HigherToposTheory

-- Sheaves on a coherent space are compactly generated (HTT Proposition 6.5.4.4)
example : List Lean.Name :=
  [``HigherToposTheory.compactRestriction,
    ``HigherToposTheory.compactRestriction_evalAtVertex,
    ``HigherToposTheory.exists_compactOpenLimit_spaces,
    ``HigherToposTheory.isFullyFaithful_compactRestriction,
    ``HigherToposTheory.isSmallKappaContinuous_compactRestriction,
    ``HigherToposTheory.compactOpensOrderHom,
    ``HigherToposTheory.exists_leftAdjoint_compactRestriction,
    ``HigherToposTheory.compactOpenPresheavesIso,
    ``HigherToposTheory.isKappaAccessibleQuasicategory_compactOpenPresheaves,
    ``HigherToposTheory.isCompactlyGeneratedQuasicategory_sheavesOfSpace,
    ``HigherToposTheory.isCompactlyGeneratedQuasicategory_sheavesOfSpace_ulift]
