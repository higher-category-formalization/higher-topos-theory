module

import HigherToposTheory

open HigherToposTheory

-- Adapter connecting HTT Proposition 7.2.2.12 to BandedGerbeCompatibility (HTT Lemma 7.2.2.24)
example : List Lean.Name := [
  ``BandedGerbeEMAdapter.sphereEvaluationHom_comp_cotensorComparisonIso,
  ``BandedGerbeEMAdapter.isMonHom_cotensorComparisonIso,
  ``BandedGerbeEMAdapter.truncationComparisonIso,
  ``BandedGerbeEMAdapter.homMk_comp_truncationComparisonIso,
  ``BandedGerbeEMAdapter.isMonHom_truncationComparisonIso,
  ``BandedGerbeEMAdapter.exists_fibreFunctorAt_iso_edge,
  ``BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_eq_of_cone,
  ``BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_id,
  ``BandedGerbeEMAdapter.castSphereHomotopyGroupData,
  ``BandedGerbeEMAdapter.family_eval_totalMap,
  ``BandedGerbeEMAdapter.canonicalSphereHomotopyGroupTotalMap_eq_of_homMk_eq,
  ``BandedGerbeEMAdapter.exists_pureProp72212GrpInput_areHomotopic,
  ``BandedGerbeEMAdapter.nonempty_pureProp72212GrpInput,
  ``BandedGerbeEMAdapter.nonempty_pureProp72212CommGrpInput,
  ``BandedGerbeEMAdapter.exists_pureProp72212CommGrpInput_areHomotopic,
  ``BandedGerbeEMAdapter.rlp_monomorphisms_bandedGerbePrecomposition_grp,
  ``BandedGerbeEMAdapter.hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_unconditional,
  ``BandedGerbeEMAdapter.rlp_monomorphisms_bandedGerbePrecomposition_commGrp,
  ``BandedGerbeEMAdapter.hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp_unconditional
]
