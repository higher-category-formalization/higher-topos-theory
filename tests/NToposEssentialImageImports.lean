module

import HigherToposTheory.Chapter6.NToposEssentialImage

/-! The module `HigherToposTheory.Chapter6.NToposEssentialImage` alone exposes its results, together
with the induction, cover, kernel-pair and truncation API that their statements and proofs use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``SiteSheaves.nonempty_iso_rightAdjoint_printedYonedaVertex,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_coproduct,
    ``SiteSheaves.exists_isTruncatedMorphism_cechNerve_degree_one,
    ``isTruncatedObject_rightAdjoint_of_forall_isNEfficientGroupoid, ``IsCoproductDiagram]
