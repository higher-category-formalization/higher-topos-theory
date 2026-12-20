module

import HigherToposTheory.Chapter2.UnequalStrictFibers

/-! An explicit inner fibration with different strict fibers over isomorphic objects. -/

open CategoryTheory Limits Opposite HigherToposTheory
open scoped Simplicial

namespace UnequalStrictFibersExamples

open UnequalStrictFibers

-- The witness is a vertex of the actual pullback and projects to the source object.
example :
    (pullback.fst (nerveMap selectFalse) (NerveSimplices.point (Codiscrete.mk false))).app
      (op ⦋0⦌) falseVertex = nerveEquiv.symm (Codiscrete.mk ()) := by
  rw [falseVertex, ← SSet.yonedaEquiv_comp, pullback.lift_fst]
  exact SSet.yonedaEquiv.apply_symm_apply _

-- Both strict pullback projections are inner fibrations by base change.
example (b : Bool) :
    SSet.InnerFibration (pullback.snd (nerveMap selectFalse)
      (NerveSimplices.point (Codiscrete.mk b))) :=
  ⟨SSet.innerFibrations.pullback_snd _ _ innerFibration.mem⟩

-- Even a map from the first strict fiber to the second would give a vertex in the latter.
example : IsEmpty (fiber false ⟶ fiber true) :=
  ⟨fun f ↦ isEmpty_trueVertices.false (f.app (op ⦋0⦌) falseVertex)⟩

end UnequalStrictFibersExamples
