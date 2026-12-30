module

import HigherToposTheory

/-! Public import checks for HTT Definition 5.5.3.1 in the form of HTT §1.2.11. -/

open HigherToposTheory

example : List Lean.Name :=
  [``HigherToposTheory.mem_prRAt_one_iff_mem_catInfinitySubcategory,
   ``HigherToposTheory.prRAt_eq_catInfinitySubcategory,
   ``HigherToposTheory.isEdgeDeterminedSubcomplex_prRAt,
   ``HigherToposTheory.isEdgeDeterminedSubcomplex_prR,
   ``HigherToposTheory.mem_prLAt_one_iff_mem_catInfinitySubcategory,
   ``HigherToposTheory.prLAt_eq_catInfinitySubcategory,
   ``HigherToposTheory.isEdgeDeterminedSubcomplex_prLAt]
