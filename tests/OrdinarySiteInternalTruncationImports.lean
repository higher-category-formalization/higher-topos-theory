module

import HigherToposTheory

open HigherToposTheory.OrdinarySiteInternalTruncation

example : List Lean.Name :=
  [``SheafSpace,
    ``InternalZeroSheaves,
    ``internal_truncated_iff_ambient,
    ``internalInclusion,
    ``internalTruncationFunctor,
    ``internalToAmbient,
    ``internalToAmbient_forget,
    ``internalAmbientEquivalence,
    ``internalAmbientEquivalence_functor,
    ``internalOrdinarySiteEquivalence,
    ``WielandAmbient,
    ``wielandAmbientEquivalence,
    ``wielandInternalEquivalence]
