module

import HigherToposTheory

-- HTT Proposition 5.5.3.11: presentable undercategories
example : List Lean.Name :=
  [ ``HigherToposTheory.admitsSmallColimits_simplicialUndercategory_of_diagram,
    ``HigherToposTheory.IsPresentableQuasicategory.simplicialUndercategory,
    ``HigherToposTheory.isIndAccessible_and_admitsSmallColimits_simplicialUndercategory,
    ``HigherToposTheory.IsPresentableQuasicategory.fatUndercategory,
    ``HigherToposTheory.isPresentableQuasicategory_printedPresheaves,
    ``HigherToposTheory.isPresentableQuasicategory_spaces,
    ``HigherToposTheory.isPresentableQuasicategory_iff_isIndAccessible,
    ``HigherToposTheory.printedYonedaEmbedding_isFullyFaithful ]
