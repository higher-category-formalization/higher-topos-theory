module

import HigherToposTheory.Chapter1.DiscreteNerves
import HigherToposTheory.Chapter1.NerveWarning

open CategoryTheory HigherToposTheory

/-- The comparison is exposed: its object map unfolds to the identity. -/
example (C : Type) [SmallCategory C] (x : discreteSimplicialCategory (Cat.of C)) :
    (discreteSingularComparison C).obj x = x :=
  rfl

/-- The isomorphism instance is found with the topological nerve as target. -/
noncomputable example (C : Type) [SmallCategory C] :
    simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C)) ≅
      topologicalNerve (TopologicalCategory.discreteTopologicalCategory C) :=
  asIso (simplicialNerveFunctor.map (discreteSingularComparison C))

example : List Lean.Name := [
  ``HigherToposTheory.discreteSingularComparison,
  ``HigherToposTheory.discreteSingularVertexFunctor,
  ``HigherToposTheory.discreteSingularComparison_obj,
  ``HigherToposTheory.discreteSingularComparison_map_app,
  ``HigherToposTheory.isIso_discreteSingularComparison_map,
  ``HigherToposTheory.isIso_simplicialNerveFunctor_map_discreteSingularComparison,
  ``HigherToposTheory.discreteTopologicalNerveIso,
  ``HigherToposTheory.discreteTopologicalNerveIso_hom,
  ``HigherToposTheory.exists_innerHorn_two_fillers_simplicialThickening,
  ``HigherToposTheory.simplicialNerve_simplicialThickening_not_iso_nerve,
  ``HigherToposTheory.simplicialNerve_simplicialThickening_not_iso_ordinaryNerve,
  ``HigherToposTheory.exists_innerHorn_two_fillers_realizedThickening,
  ``HigherToposTheory.topologicalNerve_realizedThickening_not_iso_nerve,
  ``HigherToposTheory.topologicalNerve_realizedThickening_not_iso_ordinaryNerve]
