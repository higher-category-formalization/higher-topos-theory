module

import HigherToposTheory

-- ConstantHypercoverings (HTT Lemma 6.5.3.5)
example : List Lean.Name :=
  [``HigherToposTheory.Hypercovering.exists_finite_weakEquivalence_rightCommaLink,
    ``HigherToposTheory.Hypercovering.simplexVertex_eq_degreeVertex,
    ``HigherToposTheory.Hypercovering.evalAtDegree_coskeleton,
    ``HigherToposTheory.Hypercovering.exists_isLimitDiagram_const,
    ``HigherToposTheory.IsInfinityTopos.isHypercovering_const,
    ``HigherToposTheory.IsInfinityTopos.isHypercovering_const_anyUniverse]
