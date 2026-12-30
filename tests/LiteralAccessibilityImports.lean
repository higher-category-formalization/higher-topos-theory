module

import HigherToposTheory.Chapter6.LiteralAccessibility

open HigherToposTheory

-- HTT Definitions 5.4.2.1 and 5.5.0.1
example : List Lean.Name :=
  [``isIndKappaAccessible_iff,
   ``isIndAccessible_iff,
   ``isPresentableQuasicategory_iff_isIndAccessible,
   ``AccessibleFunctorsDefinition.isKappaAccessible_iff_isIndKappaAccessible,
   ``AccessibleFunctorsDefinition.isAccessible_iff_isIndAccessible]

-- HTT 5.4.2.7, 5.4.5.15, 5.4.5.16, 5.4.6.1, 5.5.1.2, 5.5.1.6, 5.5.1.8, 5.5.2.5, 5.5.4.2
example : List Lean.Name :=
  [``isIndKappaAccessible_printedPresheaves,
   ``isIndAccessible_printedPresheaves,
   ``isIndKappaAccessible_spaces,
   ``isIndAccessible_spaces,
   ``IsIndKappaAccessible.simplicialUndercategory,
   ``IsIndAccessible.simplicialUndercategory,
   ``IsIndKappaAccessible.isKappaCofinal_compactOvercategoryMap,
   ``isIndAccessible_essentialImageSubcategory_tfae,
   ``isIndAccessible_and_admitsSmallColimits_of_isLocalization,
   ``isIndAccessible_and_admitsSmallColimits_spaces,
   ``isIndAccessible_and_admitsSmallColimits_nerve_iff_isLUB,
   ``IsLocalizationEndofunctor.isIndAccessible_tfae]
