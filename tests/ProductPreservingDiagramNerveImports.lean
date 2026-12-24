module

import HigherToposTheory

open CategoryTheory HigherToposTheory

universe u

example : List Lean.Name :=
  [``StrictDiagram.evalNerve,
    ``StrictDiagram.isFullyFaithful_eval,
    ``StrictDiagram.CovDiagram.IsCof.slice,
    ``isLimitDiagram_strictKanCone_discrete_iff,
    ``isFiniteProductPreserving_strictKanDiagramNerve_iff,
    ``ProductPreservingDiagramModel.isDerivedHom_of_isCofibrant,
    ``ProductPreservingDiagramModel.uncurry_bifibrantEvaluation,
    ``ProductPreservingDiagramModel.isFullyFaithful_bifibrantEvaluation,
    ``ProductPreservingDiagramModel.bifibrantComparison_ι,
    ``ProductPreservingDiagramModel.categoricalEquivalences_bifibrantComparison]

/-- The nerve of `A°` is an ∞-category, because its Kan mapping spaces are found by instance
search. -/
example (C : Type u) [SmallCategory C] [Limits.HasFiniteProducts C] :
    (SimplicialNerve (ProductPreservingDiagramModel.BifibrantDiagram C)).Quasicategory :=
  SimplicialNerve.quasicategory _
