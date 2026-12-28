module

public import HigherToposTheory.Chapter7.WielandCochainPath
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter4.WeaklyContractibleRightAnodyneJoins

/-!
# Surjectivity of the universal coboundary

Every positive-degree cocycle on a standard simplex admits a primitive.
This lets us descend translation-invariant maps along the coboundary.
-/

public section

open CategoryTheory Simplicial SSet HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Lift a simplex through the coboundary fibration, starting with zero at its first vertex. -/
theorem coboundary_surjective (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    Function.Surjective ((coboundaryToCocycles (ZMod 2) n).app i) := by
  intro y
  let v := stdSimplex.{0}.map (SimplexCategory.const ⦋0⦌ i.unop 0)
  have hv := anodyneExtensions_vertex_of_isWeaklyContractible v
    (isWeaklyContractible_stdSimplex i.unop)
  have hl : HasLiftingProperty v (coboundaryToCocycles (ZMod 2) n) :=
    hv _ (mem_fibrations _)
  have sq : CommSq (coZero n) v (coboundaryToCocycles (ZMod 2) n)
      (SSet.yonedaEquiv.symm y) := by
    constructor
    apply SSet.yonedaEquiv.injective
    exact @Subsingleton.elim _ (subsingleton_cocycles_obj (Nat.zero_lt_succ n)) _ _
  refine ⟨SSet.yonedaEquiv sq.lift, ?_⟩
  rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]

/-- The universal coboundary can be cancelled on the left in descent equations. -/
theorem coboundary_epi (n : ℕ) : Epi (coboundaryToCocycles (ZMod 2) n) :=
  (NatTrans.epi_iff_epi_app _).2 fun i ↦
    (CategoryTheory.epi_iff_surjective _).2 (coboundary_surjective n i)

end HigherToposTheory.WielandTower
