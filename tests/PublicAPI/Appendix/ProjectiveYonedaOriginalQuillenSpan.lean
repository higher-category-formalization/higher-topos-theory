module

import HigherToposTheory

open HigherToposTheory.ProjectiveYoneda

example : List Lean.Name :=
  [``HigherToposTheory.SimplicialModelCat.QuillenEquivalence,
    ``HigherToposTheory.SimplicialModelCat.exists_categoricalEquivalence_of_quillenSpan,
    ``exists_originalQuillenSpan_of_categoricalEquivalence,
    ``HigherToposTheory.SimplicialModelCat.exists_liftedCategoricalEquivalence_of_quillenSpan,
    ``exists_liftedCategoricalEquivalence_iff_exists_originalQuillenSpan,
    ``exists_liftedCategoricalEquivalence_iff_isJoinedTo_in_larger_universe,
    ``exists_categoricalEquivalence_iff_isJoinedTo_in_larger_universe]
