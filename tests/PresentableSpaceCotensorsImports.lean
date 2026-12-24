module

import HigherToposTheory.Chapter5.PresentableSpaceCotensors
import HigherToposTheory.Chapter6.PresentableDescent

open HigherToposTheory

example : List Lean.Name :=
  [``IsPresentableQuasicategory.admitsSmallLimits,
    ``IsPresentableQuasicategory.admitsFiniteColimits_op,
    ``IsPresentableQuasicategory.nonempty_spaceCotensor,
    ``IsPresentableQuasicategory.exists_naturalCotensorIso,
    ``NaturalCotensorIso.exists_equivalence,
    ``IsSpaceCotensor.comp_weakEquivalence,
    ``SpaceCotensor.isIso_map,
    ``SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_descent_of_isPresentable]
