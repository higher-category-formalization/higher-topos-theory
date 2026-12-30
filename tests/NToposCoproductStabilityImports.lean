module

import HigherToposTheory.Chapter6.NToposCoproductStability

/-! The module `HigherToposTheory.Chapter6.NToposCoproductStability` alone exposes its results,
together with the induction and coproduct API that their statements use. -/

open HigherToposTheory

example : List Lean.Name :=
  [``SiteSheaves.exists_comp_eq_of_isLocalEquivalence,
    ``SiteSheaves.isLocalEquivalence_of_isLocallySurjective_of_isMonomorphism_valueAt,
    ``SiteSheaves.isMonomorphism_colimitConeLeg,
    ``SiteSheaves.isMonomorphism_valueAt_coproductComparison,
    ``SiteSheaves.isLocallySurjective_coproductComparison,
    ``SiteSheaves.exists_comp_eq_of_isCoproductDiagram,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_hasDisjointCoproducts,
    ``SiteSheaves.essentialImageProperty_of_isTruncatedObject_of_isEffectiveGroupoid_iff_of_coproduct,
    ``DisjointCoproductPullback.HasDisjointCoproducts, ``IsCoproductDiagram]
