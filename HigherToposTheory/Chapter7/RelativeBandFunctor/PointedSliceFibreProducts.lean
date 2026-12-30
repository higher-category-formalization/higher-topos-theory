module

import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.BandedGerbeLemma
import HigherToposTheory.Chapter7.RelativeBandFunctor

/-! # Finite products for the pointed fibre in a gerbe slice -/

open CategoryTheory Limits SSet
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

private theorem preservesFiniteProducts_pointedSliceFibreFunctor
    {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (hS : IsInfinityTopos.{u, u + 1} (sliceAt X S))
    (α : ArrowShape.{u + 1} ⟶ sliceAt X S)
    (hα : sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (P : SlicePullback (SSet.const (SSet.yonedaEquiv (sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge)) :
    PreservesFiniteProducts (slicePullbackFibreFunctor P) := by
  let : (sliceAt X S).Quasicategory := quasicategory_simplicialOvercategory _
  have h : IsFinal (sliceAt X S) (SSet.yonedaEquiv (sourcePoint ≫ α)) := by
    rw [hα, SSet.yonedaEquiv_const]
    exact isFinal_overcategoryVertex_id S
  exact preservesFiniteProducts_slicePullbackFibreFunctor hS h P

end HigherToposTheory.RelativeBandFunctor
