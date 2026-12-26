module

import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter5.PresentableTruncationTowerFibration

/-!
# Example for truncation tower coCartesian fibrations of presentable ∞-categories

The nerve `C` of the two-element lattice `Bool`, in the universe of large presentable
∞-categories, is presentable by HTT Remark 5.5.2.5 and is not an ∞-topos, so the
∞-topos specialization of `TruncationTowerFibration` does not apply to it.
Applying `PresentableTruncationTowerFibration` yields unconditionally that `proj C`,
`pretowerProj C`, `topToNatCorrespondence C 0`, and `natToNatCorrespondence C (Nat.zero_le 1)`
are all coCartesian fibrations.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.TruncationTowerFibration
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.PresentableTruncationTowerFibration

private abbrev C : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentable_C : IsPresentableQuasicategory.{0, 1} C :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- All four truncation-tower projections over `C = nerve (ULift.{1} Bool)` are
unconditionally coCartesian fibrations via presentability. -/
example :
    IsCocartesianFibration (proj C) ∧
    IsCocartesianFibration (pretowerProj C) ∧
    IsCocartesianFibration (topToNatCorrespondence C 0).projection ∧
    IsCocartesianFibration (natToNatCorrespondence C (Nat.zero_le 1)).projection :=
  ⟨isCocartesianFibration_proj_of_isPresentableQuasicategory.{0, 0} isPresentable_C,
   isCocartesianFibration_pretowerProj_of_isPresentableQuasicategory.{0, 0} isPresentable_C,
   isCocartesianFibration_topToNatCorrespondence_of_isPresentableQuasicategory.{0, 0}
     isPresentable_C 0,
   isCocartesianFibration_natToNatCorrespondence_of_isPresentableQuasicategory.{0, 0}
     isPresentable_C (Nat.zero_le 1)⟩

end HigherToposTheory.Examples.PresentableTruncationTowerFibration
