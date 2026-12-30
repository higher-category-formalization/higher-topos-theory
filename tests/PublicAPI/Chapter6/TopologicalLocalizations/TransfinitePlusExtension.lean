module

import HigherToposTheory

/-!
Root exposure check for `HigherToposTheory.Chapter6.TopologicalLocalizations.TransfinitePlusExtension`
(step (b) of HTT Proposition 6.2.2.7).
-/

open HigherToposTheory

example : List Lean.Name := [
  ``coneLeg_nerveIicRightConeIso,
  ``stageEdge,
  ``homMk_comp_homMk_of_triangle,
  ``exists_edge_of_triangle,
  ``homMk_stageEdge_comp,
  ``PlusSplit,
  ``plusSplit_of_mem_coveringMonos,
  ``exists_homMk_comp_eq_of_plusSplit,
  ``exists_homMk_comp_eq_of_isTransfinitePlus,
  ``PlusSplitSpheres,
  ``plusSplit_sphereLiftArrow_zero,
  ``plusIterationIsSheaf_of_plusSplitSpheres,
  ``exists_isKappaCompactObject_sphereLiftArrow,
  ``exists_plusIterationIsSheaf_of_plusSplitSpheres,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusSplitSpheres,
  ``plusSplit_of_isIso_plus_map,
  ``PlusInvertsHigherSpheres,
  ``plusSplitSpheres_of_plusInvertsHigherSpheres,
  ``isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusInvertsHigherSpheres]
