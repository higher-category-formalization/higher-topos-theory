module

import HigherToposTheory

open HigherToposTheory.DoldKanHomConeFibers

-- Dold–Kan homotopy fibers of Hom complexes of cones and cocones (HTT 4.4.5.1 input, Hub #4097)
example : List Lean.Name := [
  ``fibHomIsoFiberComplex,
  ``homConeToPath,
  ``homConeToPath_f_descCochain,
  ``fibration_doldKanMap_homComplexPrecomp_inr,
  ``isPullback_homCone,
  ``isPullback_doldKanMap_homCone,
  ``fibHomCovIsoFiberComplex,
  ``homCoconeToPath,
  ``homCoconeToPath_f_apply,
  ``fibration_doldKanMap_homComplexPostcomp_fst,
  ``isPullback_homCocone,
  ``isPullback_doldKanMap_homCocone]
