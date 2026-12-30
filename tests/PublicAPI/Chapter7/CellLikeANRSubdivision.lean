module

import HigherToposTheory

/-!
# Public API check for `HigherToposTheory.Chapter7.CellLikeANRSubdivision`
-/

open HigherToposTheory.CellLikeANRSubdivision

example : List Lean.Name :=
  [``prismComplex,
   ``prismBoundary,
   ``prismHomeo,
   ``prismHomeo_snd_eq_zero_iff,
   ``prismHomeo_snd_eq_one_iff,
   ``geomEvalFun,
   ``GeomSubdivision,
   ``GeomSubdivision.evalMap,
   ``GeomSubdivision.evalHomeo,
   ``GeomSubdivision.evalHomeo_apply_val,
   ``geomOfComplex,
   ``Subcomplex,
   ``Subcomplex.IsFull,
   ``geomBary,
   ``relBarySd,
   ``relBarySdIter,
   ``haver_lemma1_subdivision]
