module

public import HigherToposTheory.Chapter5.HomologicalWhitehead
public import HigherToposTheory.Chapter5.WallCoverCellBasis

/-!
# Homological Whitehead for actual simplicial covers

The relative homology of the pulled-back pair detects the weak equivalence
of the lifted inclusion when both realizations upstairs are simply connected.
This is the terminal comparison upstairs for HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory.WallBoundary

open RelativeDiskAttachment

variable {G : Type u} [Group G]

/-- An integral-acyclic covered pair with simply connected realizations has a
geometric weak equivalence as its actual lifted inclusion. -/
theorem coveredPair_geometricWeakEquivalence_of_isZero_homology
    (P : SSetPair.{u}) (α : P.right ⟶ BG G)
    (hA : SimplyConnectedSpace (toTop.obj (simplicialCover (P.hom ≫ α))))
    (hB : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ n, IsZero ((coveredAttachmentPair P α).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) n)) :
    simplicialGeometricWeakEquivalences (simplicialCover.map P.hom α) :=
  simplyConnectedHomologicalWhitehead _ hA hB fun n ↦
    isIso_homologyMap_of_isZero_pairHomology (coveredAttachmentPair P α) _ n
      (hZero n) (hZero (n + 1))

end HigherToposTheory.WallBoundary
