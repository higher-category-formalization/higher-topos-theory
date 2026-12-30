module

import HigherToposTheory

/-- Root public-API export check for `HigherToposTheory.Chapter5.CompactlyGeneratedTruncation`
(corrected HTT Corollary 5.5.7.4 and Hub `#3300` refutation witnesses). -/
example : List Lean.Name :=
  [ ``HigherToposTheory.IsColimitDiagram.isHomotopyTruncated_rightMappingSpace
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isTruncatedObject_iff_forall_isKappaCompactObject
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isTruncatedObject_colimitConeApex_of_isKappaFiltered
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.hasSmallKappaFilteredColimits_truncatedObjects
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncatedObjects_ι
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationLeftAdjoint
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isSmallKappaContinuous_truncationEndofunctor
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.preserves_isKappaCompactObject_truncationLeftAdjoint
  , ``HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects_of_leftAdjoint
  , ``HigherToposTheory.IsKappaAccessibleQuasicategory.isKappaCompactObject_truncatedObjects_iff_exists_retract
  , ``HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.isKappaCompactlyGeneratedQuasicategory_truncatedObjects
  , ``HigherToposTheory.IsKappaCompactlyGeneratedQuasicategory.exists_truncation_corrected_5_5_7_4
  , ``HigherToposTheory.Erratum3300.Clause5Alg
  , ``HigherToposTheory.Erratum3300.Clause5Hom
  , ``HigherToposTheory.Erratum3300.Clause5Alg.hom_ext
  , ``HigherToposTheory.Erratum3300.clause5Support
  , ``HigherToposTheory.Erratum3300.clause5Thin
  , ``HigherToposTheory.Erratum3300.clause5SupportReflector
  , ``HigherToposTheory.Erratum3300.clause5SupportUnit
  , ``HigherToposTheory.Erratum3300.clause5_subterminal_iff
  , ``HigherToposTheory.Erratum3300.clause5_hom_to_thin_iff
  , ``HigherToposTheory.Erratum3300.clause5_retract_thin_iff
  , ``HigherToposTheory.Erratum3300.clause5Stage
  , ``HigherToposTheory.Erratum3300.clause5FilteredDiagram
  , ``HigherToposTheory.Erratum3300.clause5ColimitApex
  , ``HigherToposTheory.Erratum3300.clause5ColimitCocone
  , ``HigherToposTheory.Erratum3300.isColimit_clause5ColimitCocone
  , ``HigherToposTheory.Erratum3300.clause5_not_preservesColimit_of_nonempty_Y_missing_X
  , ``HigherToposTheory.Erratum3300.clause5FiniteXGen
  , ``HigherToposTheory.Erratum3300.clause5_preservesFilteredColimits_finiteXGen
  , ``HigherToposTheory.Erratum3300.clause5FiniteThin
  , ``HigherToposTheory.Erratum3300.clause5_exists_omegaCompact_retract_iff
  , ``HigherToposTheory.Erratum3300.clause5_atomY_not_retract_of_support_omegaCompact
  , ``HigherToposTheory.Erratum3300.Clause3Alg
  , ``HigherToposTheory.Erratum3300.Clause3Hom
  , ``HigherToposTheory.Erratum3300.Clause3Alg.hom_ext
  , ``HigherToposTheory.Erratum3300.clause3Closure
  , ``HigherToposTheory.Erratum3300.clause3Closure_apply
  , ``HigherToposTheory.Erratum3300.Clause3ClosedSupport
  , ``HigherToposTheory.Erratum3300.clause3Thin
  , ``HigherToposTheory.Erratum3300.clause3Support
  , ``HigherToposTheory.Erratum3300.clause3_hom_to_thin_iff
  , ``HigherToposTheory.Erratum3300.clause3FixedPointProbe
  , ``HigherToposTheory.Erratum3300.clause3FixedPointProbeHomEquiv
  , ``HigherToposTheory.Erratum3300.clause3AtomY
  , ``HigherToposTheory.Erratum3300.mem_clause3AtomY_iff
  , ``HigherToposTheory.Erratum3300.clause3FiniteNoYSupport
  , ``HigherToposTheory.Erratum3300.iSup_clause3FiniteNoYSupport_eq_top
  , ``HigherToposTheory.Erratum3300.clause3_compact_closedSupport_iff
  , ``HigherToposTheory.Erratum3300.clause3_not_omegaCompact_support_fixedPointProbe
  , ``HigherToposTheory.Erratum3300.clause3_preservesFilteredColimits_fixedPointProbe
  ]
