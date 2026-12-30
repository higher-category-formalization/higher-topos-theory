module

import HigherToposTheory

-- EtaleRepresentabilityClassifier (toward HTT Lemma 6.3.5.25)
example : List Lean.Name :=
  [``HigherToposTheory.EtaleRepresentabilityClassifier.cocartesianFibrationEquivalence_of_vertexFibers,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrows,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.quasicategory_lTopEtaleArrows,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.mem_lTopEtaleArrows_obj_zero,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsSource,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsTarget,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.range_constantArrowFunctor_le_lTopEtaleArrows,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsIdSection,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsIdSection_ι,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsIdSection_comp_source,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.lTopEtaleArrowsIdSection_comp_target,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isQuasicategoryLeftAdjoint_lTopEtaleArrowsIdSection,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isEtaleLeftGeometricMorphism_lTopEdge_of_isEtale,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.exists_pushoutSquare_lTopEtaleArrows,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.categoricalEquivalences_etaleSliceFunctor_of_isFullyFaithful,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.CoherentSliceClassifier,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.CoherentSliceClassifier.categoricalEquivalences_comparison,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.coherentSliceClassifier_of_etaleArrows,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.MarkedArrowOver,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.MarkedArrowOver.homMk_comp,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.exists_markedArrowOver_of_homMk_eq,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.exists_markedYoneda_lift,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isIso_fiberComparison_of_mateSquare,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isIso_eval_largeSheaves_of_isIso,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.evalLTopPresheafEdge,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.MarkedMateTransportData,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isIso_markedYoneda_at_topos,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isEquivalenceEdge_markedYoneda_of_mateTransport,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isLTopSheaf_of_markedYoneda_equivalence,
    ``HigherToposTheory.EtaleRepresentabilityClassifier.isPullbackSquare_iff_of_equivalence_conjugation]
