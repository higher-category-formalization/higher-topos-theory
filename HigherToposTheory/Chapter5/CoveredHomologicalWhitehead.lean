module

public import HigherToposTheory.Chapter5.HomologicalWhitehead
public import HigherToposTheory.Chapter5.WallCoverRelativeHomology

import all HigherToposTheory.Chapter5.SimplicialCoverMappingCylinder
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# Homological Whitehead for actual simplicial covers

The relative homology of the pulled-back pair detects the weak equivalence
of the lifted inclusion when both realizations upstairs are simply connected.
The covered mapping cylinder provides the comparison for an arbitrary map.
This is the terminal comparison upstairs for HTT Remark 5.4.1.6.
-/

public section

open CategoryTheory Limits SSet
open LeanFormalizations.Quasicategories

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

private theorem coveredPair_eq_pairOf_mapOver {A B : SSet.{u}} (i : A ⟶ B) [Mono i]
    {β : A ⟶ BG G} {α : B ⟶ BG G} (h : i ≫ α = β) :
    coveredAttachmentPair (SSetPair.of i) α = SSetPair.of (simplicialCover.mapOver i h) := by
  subst β
  have hi : simplicialCover.map i α = simplicialCover.mapOver i rfl := by
    ext k x
    exact (simplicialCover.mapOver_app i rfl k x).symm
  unfold coveredAttachmentPair
  congr

/-- The covered cylinder pair formed with the restricted classifier is isomorphic
to the mapping-cylinder pair of the actual lifted map. -/
noncomputable def coveredMappingCylinderPairIso {A B : SSet.{u}}
    (f : A ⟶ B) (α : B ⟶ BG G) :
    coveredAttachmentPair (mappingCylinderPair f) (cylProj f ≫ α) ≅
      mappingCylinderPair (simplicialCover.map f α) := by
  have h : cylLeft f ≫ (cylProj f ≫ α) = f ≫ α := by rw [← Category.assoc, cylLeft_comp_proj]
  exact eqToIso (coveredPair_eq_pairOf_mapOver (cylLeft f) h) ≪≫
    simplicialCover.mappingCylinderPairIso f α

/-- Vanishing integral relative homology of the covered mapping cylinder detects
a geometric weak equivalence of the actual lifted map of simply connected covers. -/
theorem coveredMap_geometricWeakEquivalence_of_isZero_cylinderHomology
    {A B : SSet.{u}} (f : A ⟶ B) (α : B ⟶ BG G)
    (hA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hB : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ n, IsZero ((coveredAttachmentPair (mappingCylinderPair f) (cylProj f ≫ α)).homology
      (AddCommGrpCat.of (ULift.{u} ℤ)) n)) :
    simplicialGeometricWeakEquivalences (simplicialCover.map f α) := by
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  apply simplyConnectedHomologicalWhitehead _ hA hB
  apply (isZero_mappingCylinderPair_homology_iff (simplicialCover.map f α) R).1
  intro n
  exact ((SSetPair.homologyFunctor R n).mapIso (coveredMappingCylinderPairIso f α)).isZero_iff.mp
    (hZero n)

/-- Vanishing normalized relative group-ring homology of the covered mapping
cylinder implies a geometric weak equivalence of the actual lifted map. -/
theorem coveredMap_geometricWeakEquivalence_of_isZero_groupRingHomology
    {A B : SSet.{u}} (f : A ⟶ B) (α : B ⟶ BG G)
    (hA : SimplyConnectedSpace (toTop.obj (simplicialCover (f ≫ α))))
    (hB : SimplyConnectedSpace (toTop.obj (simplicialCover α)))
    (hZero : ∀ n, IsZero ((coverNormalizedRelative (mappingCylinderPair f)
      (cylProj f ≫ α)).homology n)) :
    simplicialGeometricWeakEquivalences (simplicialCover.map f α) := by
  apply coveredMap_geometricWeakEquivalence_of_isZero_cylinderHomology f α hA hB
  intro n
  let F := forget₂ (ModuleCat.{u} (MonoidAlgebra ℤ G)) AddCommGrpCat.{u}
  exact (coverNormalizedRelativeIntegralHomologyIso (mappingCylinderPair f)
    (cylProj f ≫ α) n).isZero_iff.mp (F.map_isZero (hZero n))

end HigherToposTheory.WallBoundary
