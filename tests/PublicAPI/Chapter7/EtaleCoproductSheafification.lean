import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``restrictedEtaleYoneda, ``restrictedEtaleYoneda_isSheaf, ``coproductRestriction,
    ``coproductRestriction_imageSieve, ``sheafifyCoproductRestriction,
    ``toSheafify_coproductRestriction,
    ``coproductRestriction_chart,
    ``coproductRestriction_locallyInjective,
    ``coproductRestriction_locallySurjective,
    ``coproductRestriction_naturality,
    ``etaleCoproductLeg_cover,
    ``isOpenImmersion_etaleCoproductLeg,
    ``realizationCharts]
