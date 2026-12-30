module

import HigherToposTheory

/-! Public import checks for the objectwise opposite on Cat∞. -/

example : List Lean.Name :=
  [``HigherToposTheory.CatInfinityObjectwiseOpposite.restrictNerve_rlp_monomorphisms,
   ``HigherToposTheory.CatInfinityObjectwiseOpposite.exists_lift,
   ``HigherToposTheory.CatInfinityObjectwiseOpposite.objectwiseOpposite,
   ``HigherToposTheory.CatInfinityObjectwiseOpposite.objectwiseOpposite_vertex,
   ``HigherToposTheory.CatInfinityObjectwiseOpposite.oppositeEdge_edgeEquiv,
   ``HigherToposTheory.CatInfinityObjectwiseOpposite.ambientOppositeEdge_val]
