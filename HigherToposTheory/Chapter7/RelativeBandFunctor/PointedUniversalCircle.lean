module

public import HigherToposTheory.Chapter7.RelativeBandFunctor.UniversalCircleMark
public import HigherToposTheory.Chapter7.RelativeBandFunctor.CircleGerbeSplitting
import all HigherToposTheory.Chapter7.RelativeBandFunctor.GerbeSquareLift

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.AbelianSheafCohomology HigherToposTheory.BandedGerbeFixedBandBridge
open HigherToposTheory.BandedGerbeCompatibility HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.LowDegreeNonabelianCohomologyDim HigherToposTheory.GerbeCohomologyClassification
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
/-- HTT 7.2.2.26 (2), pp. 734–735, for circle gerbes admitting a section.
The marked point of K(A, 2) receives a weakly contractible space of maps
in the full subcategory of genuinely banded gerbes. -/
public theorem exists_pointedUniversalCircle
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (A : CommGrp (discreteObjectsCategory X)) :
    let c := HomotopyCategory.mk (HomotopyCategory.objEquiv A.X).val
    let χ := relativeCircleMarkingClassifier hX
    let U := pullback.fst χ (nerveMap (Over.forget c))
    let p := circleBandedGerbesTarget hX A
    ∃ v : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌,
      p.app (op ⦋0⦌) v = abelianEMTarget hX 2 A ∧
      (bandedGerbesIncl 1 χ (Over.forget c)).app (op ⦋0⦌) v.val = (abelianEMObject hX 2 A).val ∧
      ∀ z : (circleBandedGerbes hX A : SSet.{u + 1}) _⦋0⦌,
        Nonempty (Edge (overcategoryVertex (Edge.id (p.app (op ⦋0⦌) z)))
          (unbandedGerbeSliceVertex (U.app (op ⦋0⦌) z.val))) →
        IsWeaklyContractible (leftMappingSpace z v) := by
  intro c χ U p
  obtain ⟨f, ν, hArrow, hS, hBand⟩ := exists_universalCircleMark hX A
  obtain ⟨v, hv, -⟩ := exists_circleBandedGerbe_of_mark hX A f ν hBand
  refine ⟨v, (congrArg ((unbandedGerbesTarget X 1).app (op ⦋0⦌) ·) hv).trans hS,
    (congrArg ((unbandedGerbesIncl X 1).app (op ⦋0⦌) ·) hv).trans hArrow, ?_⟩
  intro z ⟨s⟩
  let := isIso_leftMappingSpaceMap_circleBandedGerbes hX A z v
  apply (isWeaklyContractible_iff_of_iso
    (asIso (leftMappingSpaceMap (circleBandedGerbes hX A).ι z v))).2
  apply isWeaklyContractible_leftMappingSpace_of_circleGerbeSection hX A z v s
  rw [overcategoryArrow_unbandedGerbeSliceVertex, hv, hArrow]
  exact (isEilenbergMacLaneObject_abelianEMObject hX 2 A).1

end HigherToposTheory.RelativeBandFunctor
