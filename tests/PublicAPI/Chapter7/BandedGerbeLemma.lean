module

import HigherToposTheory

open HigherToposTheory

-- Canonical banding of K(A, n) and exact printed HTT Lemma 7.2.2.24
example : List Lean.Name := [
  ``BandedGerbeLemma.nonempty_gerbeBanding_of_commGrp,
  ``BandedGerbeLemma.nonempty_gerbeBanding_of_pointIso,
  ``BandedGerbeLemma.gerbeBanding_unique_of_pointIso,
  ``BandedGerbeLemma.canonicalGerbeBandingOfPointIso,
  ``BandedGerbeLemma.canonicalGerbeBandingOfPointIso_piData,
  ``BandedGerbeLemma.canonicalGerbeBandingOfPointIso_pullback,
  ``BandedGerbeLemma.edgeOfArrowShape,
  ``BandedGerbeLemma.edgeOfArrowShape_edge,
  ``BandedGerbeLemma.isMonHom_grpObjOfDiscreteIso,
  ``BandedGerbeLemma.rlp_monomorphisms_bandedGerbePrecomposition_lemma_7_2_2_24,
  ``BandedGerbeLemma.hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24
]
