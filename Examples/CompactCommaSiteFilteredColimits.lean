module

import HigherToposTheory.Chapter7.CompactCommaSiteFilteredColimits
import HigherToposTheory.Chapter7.CompactCommaCartesianRestriction
import HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all Examples.CompactArrowPointComma

/-! Both empty and point stages of the moving compact comma give left exact
colimits of the universal diagrams on their actual small filtered models. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open HigherToposTheory.Examples.CompactArrowPointComma (Y U V F baseChange)
open LeanFormalizations.Quasicategories
open scoped Simplicial

private theorem empty_ne_point : V ≠ U := by
  intro h
  have hT := congrArg (fun x : Y _⦋0⦌ ↦ (spaces.vertexEquiv x).obj _⦋0⦌) h
  change PEmpty = Fin 1 at hT
  exact (cast hT.symm (0 : Fin 1)).elim

set_option maxHeartbeats 550000 in
set_option backward.isDefEq.respectTransparency false in
example :
    let S := (Δ[1] : SSet.{1})
    let e : S ⟶ S := 𝟙 S
    ∃ (χ : S.op ⟶ catInfinity.{0}) (J : SSet.{1}) (q : J ⟶ S.op),
      ClassifiesLargeCocartesianFibration q χ ∧
      (∀ j : Fin 2,
        let s := SSet.yonedaEquiv (edgeEndpointPoint (opEdgeMap e) j)
        ∃ (K : SSet.{1}) (hK : FunctorToTypes.Small.{0} K)
          (k : K ⟶ pullback q (SSet.const (X := Δ[0]) s)),
          categoricalEquivalences k ∧ HigherToposTheory.IsFiltered K ∧
          letI := hK
          HigherToposTheory.IsLeftExact ((pre (k ≫ pullback.fst q (SSet.const s))).app spaces.{0} ≫
            spaceColimitFunctor K)) ∧
      baseChange.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
        baseChange.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  intro S e
  obtain ⟨χ, J, q, -, hq, hModels⟩ :=
    exists_compactArrowPointComma_filteredOppositeSiteIndex isInfinityTopos_spaces F baseChange
  refine ⟨χ, J, q, hq, ?_, ?_⟩
  · intro j s
    obtain ⟨K, hK, k, -, hk, -, hfilt, P, -⟩ := hModels s
    let : (functorSimplicialSet J spaces.{0}).Quasicategory := functorSimplicialSet_quasicategory _ _
    exact ⟨K, hK, k, hk, hfilt, P.isLeftExact
      (FilteredDiagonalBaseChange.admitsFiniteColimits_op_ihom J spaces.{0}
        isInfinityTopos_spaces.admitsFiniteColimits_op)⟩
  · intro he
    have h : edgeEndpointPoint baseChange 0 = edgeEndpointPoint baseChange 1 := congrArg SSet.const he
    rw [HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_zero,
      HigherToposTheory.Examples.CompactArrowPointComma.baseChange_endpoint_one] at h
    exact empty_ne_point (by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h)
