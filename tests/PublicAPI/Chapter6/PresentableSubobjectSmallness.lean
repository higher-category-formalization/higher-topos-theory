module

import HigherToposTheory

-- PresentableSubobjectSmallness (HTT Proposition 6.2.1.3)
example : List Lean.Name :=
  [``HigherToposTheory.small_subobject_of_isPresentable,
    ``HigherToposTheory.small_subobject_of_isAccessible,
    ``HigherToposTheory.small_subobject_of_isKappaAccessible,
    ``HigherToposTheory.InfinitySubobject.small_of_isPresentable,
    ``HigherToposTheory.InfinitySubobject.small_of_isAccessible,
    ``HigherToposTheory.InfinitySubobject.small_of_isKappaAccessible,
    ``HigherToposTheory.SubobjectVertex.isMonomorphism_overVertexEdgeStruct,
    ``HigherToposTheory.SubobjectVertex.toInfinityMonoOver,
    ``HigherToposTheory.SubobjectVertex.le_of_toInfinityMonoOver_le]
