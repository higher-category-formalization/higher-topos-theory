module

import HigherToposTheory.Chapter5.SimplicialQuillenEquivalenceChains

open HigherToposTheory HigherToposTheory.SplitUniverseQuillen.ObjectPresentation

example : List Lean.Name :=
  [``quasicategory_nerve_bifibrantCategory,
    ``categoricalEquivalences_iff_isEquivalence_leftDerived,
    ``categoricalEquivalences_of_isAssociatedRight,
    ``categoricalEquivalences_of_isAssociatedLeft_onNerves,
    ``categoricalEquivalences_of_isAssociatedRight_onNerves,
    ``exists_adjoint_equivalences_onNerves,
    ``SimplicialModelCat.IsJoinedTo.exists_categoricalEquivalence]

/-! The ∞-category of a bundled simplicial model category is visibly the nerve of the bifibrant
objects, and instance search finds that it is a quasicategory. -/

example (X : SimplicialModelCat.{0, 1}) : X.bifibrantNerve =
    nerve
      (SplitUniverseQuillen.BifibrantCategory X.carrier) := rfl

example (X : SimplicialModelCat.{1, 0}) : X.bifibrantNerve.Quasicategory := inferInstance
