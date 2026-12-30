module

import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionColimitLimitFormula
import HigherToposTheory.Chapter5.FilteredContractible

/-!
# The plus construction as a filtered colimit of limits

HTT Remark 6.2.2.12 writes `F†(C)` as a colimit over the covering sieves on `C` of limits over the
sieves. By HTT Remark 6.2.2.11 the colimit is filtered; in particular its diagram shape, the
opposite of the fiber `ρ⁻¹{C}`, is weakly contractible.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CoveringSievePlus
open scoped Simplicial

namespace HigherToposTheory.Examples.PlusConstructionColimitLimitFormula

universe u

/-- The shape of the colimit computing `F†(C)`, the covering sieves on `C` under reverse
inclusion, is weakly contractible, and `F†(C)` is the apex of a colimit cone over it. -/
example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) (x : C _⦋0⦌) :
    IsWeaklyContractible (FiberwiseKanMap.Fiber (covForget J) x).op ∧
      ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj
          (FiberwiseKanMap.Fiber (covForget J) x).op) ⟶ spaces.{u},
        simplicialRightConePoint.app _ ≫ q = SSet.const
          ((presheaves.vertexEquiv _ ((plus J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
            (ULift.up (opObjEquiv.symm x))) ∧
        IsColimitDiagram q := by
  obtain ⟨q, -, hpt, hlim, -⟩ := exists_colimit_limit_plus J F x
  exact ⟨(isFiltered_op_fiber_covForget J x).isWeaklyContractible, q, hpt, hlim⟩

end HigherToposTheory.Examples.PlusConstructionColimitLimitFormula
