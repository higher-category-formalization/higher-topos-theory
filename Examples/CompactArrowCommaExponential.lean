module

public import Examples.CompactArrowCommaRepresentation
public import HigherToposTheory.Chapter7.CompactArrowCommaExponential
import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-! In spaces, the explicit dependent-product representative is valid on the moving
empty-to-point probe of the original compact-arrow comma. -/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.IntervalCorrespondence (fixedTargetSource)
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse sectionSpacePostcomposeNatTrans)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The representing object built from the actual fixed three-point space and the universal
compact arrow represents the core on the same moving parameter edge. -/
theorem moving_compact_comma_dependentProduct :
    ∃ (e : (Δ[1] : SSet.{1}) ⟶ Y) (_ : ClassifiesArrowClass L e)
      (g : fixedTargetArrowFiber (edgeEndpointPoint e 1) ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 0))
      (_ : (arrowPullbackCorrespondence e).IsAssociatedRight g)
      (R : Y ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 0))
      (_ : IsQuasicategoryLeftAdjoint (fixedTargetSource (edgeEndpointPoint e 0)) R)
      (P : fixedTargetArrowFiber (edgeEndpointPoint e 0) ⟶ fixedTargetArrowFiber (edgeEndpointPoint e 1))
      (_ : IsQuasicategoryLeftAdjoint g P)
      (x : compactArrowCommaCore F _⦋0⦌),
      (compactArrowCommaCoreBase F).app (op ⦋0⦌) x =
        (fixedTargetSource (edgeEndpointPoint e 1)).app (op ⦋0⦌) ((R ≫ P).app (op ⦋0⦌) F) ∧
      let p := compactArrowCommaCoreBase F
      let m := rightFibrationSliceRepresentative p
        ((isRightFibration_iff_rightFibrations p).1
          (isRightFibration_compactArrowCommaCoreBase isInfinityTopos_spaces F)) x
      HasSimplicialHomotopyInverse
        ((sectionSpacePostcomposeNatTrans _ _ m.left m.w).app (op (Over.mk baseChange))) := by
  obtain ⟨e, he, g, hg, R, hR, P, hP, x, _, hxBase, hNat⟩ :=
    exists_compactArrowCommaCore_dependentProductRepresentative isInfinityTopos_spaces F
  exact ⟨e, he, g, hg, R, hR, P, hP, x, hxBase, hNat (op (Over.mk baseChange))⟩

end

end HigherToposTheory.Examples.CompactArrowPointComma
