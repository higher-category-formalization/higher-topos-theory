module

import HigherToposTheory

-- LocalicTopologicalLocalizations (HTT Proposition 6.4.5.9)
example : List Lean.Name :=
  [``HigherToposTheory.LocalicStableUnderTopologicalLocalization,
    ``HigherToposTheory.IsLocalizationFunctor.comp,
    ``HigherToposTheory.mem_invertedArrows_comp_iff,
    ``HigherToposTheory.IsTopologicalLocalization.comp,
    ``HigherToposTheory.LocalicPresheafCharacterization,
    ``HigherToposTheory.PresheafTopologicalInvertedArrowsCompose,
    ``HigherToposTheory.isTopologicalLocalization_comp_of_presheafTopologicalInvertedArrowsCompose,
    ``HigherToposTheory.localicStableUnderTopologicalLocalization_of_characterization,
    ``HigherToposTheory.invertedArrows_comp_eq_preimage,
    ``HigherToposTheory.isStronglySaturated_invertedArrows_comp_presheaves,
    ``HigherToposTheory.isPullbackStable_invertedArrows_comp_presheaves,
    ``HigherToposTheory.PresheafTopologicalInvertedArrowsMonomorphismGenerated,
    ``HigherToposTheory.presheafTopologicalInvertedArrowsCompose_of_monomorphismGenerated,
    ``HigherToposTheory.localicStableUnderTopologicalLocalization_of_monomorphismGenerated,
    ``HigherToposTheory.presheafTopologicalInvertedArrowsMonomorphismGenerated,
    ``HigherToposTheory.presheafTopologicalInvertedArrowsCompose,
    ``HigherToposTheory.localicStableUnderTopologicalLocalization_of_presheafCharacterization
]
