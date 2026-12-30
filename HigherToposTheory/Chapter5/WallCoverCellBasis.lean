module

public import HigherToposTheory.Chapter5.DiskAttachmentHomology
public import HigherToposTheory.Chapter5.SimplicialCoveringHomology

import all HigherToposTheory.Chapter5.SimplicialDiskGenerators
import all HigherToposTheory.Chapter5.SingularDiskAttachment
import Mathlib.CategoryTheory.Limits.Over

/-!
# The lifted cells of a Wall attachment

The actual simplicial presentation of a batch of relative disks has one
new top simplex for every disk. Its simplicial cover has one orbit of
new top simplices over each such disk.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeDiskAttachment

noncomputable section

variable {G : Type u} [Group G]

/-- The lift of the inclusion of the old simplicial subobject is still monic. -/
theorem mono_coverPairIn (P : SSetPair.{u}) (α : P.right ⟶ BG G) :
    Mono (simplicialCover.map P.hom α) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro k
  apply (mono_iff_injective _).2
  intro p q h
  change ((P.hom.app k) p.1, p.2) = ((P.hom.app k) q.1, q.2) at h
  have hk := (NatTrans.mono_iff_mono_app P.hom).1 inferInstance k
  exact Prod.ext ((mono_iff_injective _).1 hk (congrArg (fun t : P.right.obj k × G ↦ t.1) h))
    (congrArg (fun t : P.right.obj k × G ↦ t.2) h)

/-- The pair obtained by classifying its ambient simplicial set and restricting to its source. -/
@[expose] def coveredAttachmentPair (P : SSetPair.{u}) (α : P.right ⟶ BG G) : SSetPair.{u} :=
  letI := mono_coverPairIn P α
  SSetPair.of (simplicialCover.map P.hom α)

private def coveredNewSimplexEquiv (P : SSetPair.{u}) (α : P.right ⟶ BG G) (k : ℕ) :
    (coveredAttachmentPair P α).NewSimplex k ≃ P.NewSimplex k × G where
  toFun x :=
    let y : P.right.nonDegenerate k :=
      ⟨x.val.val.1, (simplicialCover.mem_nonDegenerate_iff α x.val.val).1 x.val.property⟩
    (⟨y, fun h ↦ x.property ((SSetPair.mem_range_nonDegenerateIn_iff _ _).2 (by
      obtain ⟨z, hz⟩ := (SSetPair.mem_range_nonDegenerateIn_iff P y).1 h
      exact ⟨(z, x.val.val.2), Prod.ext hz rfl⟩))⟩, x.val.val.2)
  invFun x :=
    let y : (coveredAttachmentPair P α).right.nonDegenerate k :=
      ⟨(x.1.val.val, x.2), (simplicialCover.mem_nonDegenerate_iff α _).2 x.1.val.property⟩
    ⟨y, fun h ↦ x.1.property ((SSetPair.mem_range_nonDegenerateIn_iff P _).2 (by
      obtain ⟨z, hz⟩ := (SSetPair.mem_range_nonDegenerateIn_iff _ y).1 h
      exact ⟨z.1, congrArg Prod.fst hz⟩))⟩
  left_inv x := Subtype.ext (Subtype.ext (Prod.eta _))
  right_inv x := Prod.ext (Subtype.ext (Subtype.ext rfl)) rfl

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)
  (α : simplicialAttachment disks ⟶ BG G)

/-- Pulling back the actual simplicial disk pushout in the slice over the
classifying space yields the pushout of its lifted attaching maps. -/
theorem liftedSimplicialAttachment_isPushout :
    let a := attachingMaps disks
    let b := boundariesIn J n
    let l := simplicialOldIn disks
    let r := simplicialSheetsIn disks
    let A := Over.mk ((a ≫ l) ≫ α)
    let B := Over.mk (l ≫ α)
    let C := Over.mk (r ≫ α)
    let D := Over.mk α
    let aOver : A ⟶ B := Over.homMk a (Category.assoc _ _ _).symm
    let bOver : A ⟶ C := Over.homMk b (by
      change b ≫ r ≫ α = (a ≫ l) ≫ α
      rw [← Category.assoc, pushout.condition])
    let lOver : B ⟶ D := Over.homMk l rfl
    let rOver : C ⟶ D := Over.homMk r rfl
    IsPushout ((simplicialCover.overFunctor G).map aOver)
      ((simplicialCover.overFunctor G).map bOver) ((simplicialCover.overFunctor G).map lOver)
      ((simplicialCover.overFunctor G).map rOver) := by
  dsimp only
  apply IsPushout.map
  exact IsPushout.of_map_of_faithful (Over.forget (BG G)) (IsPushout.of_hasPushout _ _)

/-- The classifying map induced on the simplicial attachment by the given map
of the actual topological pushout into the original target. -/
def classifyingMapOfTarget (β : TopCat.toSSet.obj Y ⟶ BG G) :
    (simplicialAttachmentPair disks).right ⟶ BG G :=
  (singularComparison disks).right ≫ TopCat.toSSet.map (extend disks) ≫ β

@[reassoc]
theorem simplicialOldIn_classifyingMapOfTarget (β : TopCat.toSSet.obj Y ⟶ BG G) :
    (simplicialAttachmentPair disks).hom ≫ classifyingMapOfTarget disks β =
      TopCat.toSSet.map f ≫ β := by
  have h : (simplicialAttachmentPair disks).hom ≫ (singularComparison disks).right =
      TopCat.toSSet.map (oldIn disks) := by
    rw [← MorphismProperty.Arrow.w (singularComparison disks)]
    change TopCat.toSSet.map (oldInRangeIso disks).hom ≫ TopCat.toSSet.map (rangeIn disks) = _
    rw [← Functor.map_comp, oldInRangeIso_hom_rangeIn]
  rw [classifyingMapOfTarget, reassoc_of% h]
  change TopCat.toSSet.map (oldIn disks) ≫ TopCat.toSSet.map (extend disks) ≫ β =
    TopCat.toSSet.map f ≫ β
  rw [← TopCat.toSSet.map_comp_assoc, oldIn_comp_extend]

/-- The lifts of the actual new top simplices, indexed by the disk and its deck label. -/
def liftedCellNewSimplexEquiv :
    J × G ≃ (coveredAttachmentPair (simplicialAttachmentPair disks) α).NewSimplex n :=
  (Equiv.prodCongr (cellNewSimplexEquiv disks) (Equiv.refl G)).trans
    (coveredNewSimplexEquiv (simplicialAttachmentPair disks) α n).symm

@[simp]
theorem liftedCellNewSimplexEquiv_val (j : J) (g : G) :
    (liftedCellNewSimplexEquiv disks α (j, g)).val.val =
      ((simplicialCell disks j).app (op ⦋n⦌) (topSimplex n), g) := by
  change (((cellNewSimplexEquiv disks) j).val.val, g) = _
  rw [cellNewSimplexEquiv_apply]
  rfl

/-- In the other degrees every nondegenerate simplex of the lifted attachment is old. -/
theorem isEmpty_liftedCellNewSimplex (k : ℕ) (hk : k ≠ n) :
    IsEmpty ((coveredAttachmentPair (simplicialAttachmentPair disks) α).NewSimplex k) :=
  ⟨fun x ↦ (isEmpty_newSimplex disks k hk).false
    (coveredNewSimplexEquiv (simplicialAttachmentPair disks) α k x).1⟩

/-- A disk's lifted top simplex transforms by the actual left deck action. -/
theorem liftedCellNewSimplex_mulLeft (j : J) (g h : G) :
    (simplicialCover.mulLeft α h).app (op ⦋n⦌)
        (liftedCellNewSimplexEquiv disks α (j, g)).val.val =
      (liftedCellNewSimplexEquiv disks α (j, h * g)).val.val := by
  simp only [liftedCellNewSimplexEquiv_val]
  rfl

/-- The comparison to the actual realized attachment carries the lifted disk to
its characteristic simplex in the singular pair, with the same deck label. -/
theorem liftedCell_singularComparison
    (β : (singularSubsetPair (Set.range (oldIn disks))).right ⟶ BG G) (j : J) (g : G) :
    (simplicialCover.map (singularComparison disks).right β).app (op ⦋n⦌)
      (liftedCellNewSimplexEquiv disks ((singularComparison disks).right ≫ β) (j, g)).val.val =
        ((characteristicSingularPairMap disks j).right.app (op ⦋n⦌) (topSimplex n), g) := by
  rw [liftedCellNewSimplexEquiv_val]
  apply Prod.ext
  · exact congrArg (fun q : simplexDiskPair n ⟶ singularSubsetPair (Set.range (oldIn disks)) ↦
      q.right.app (op ⦋n⦌) (topSimplex n)) (simplicialCellPair_singularComparison disks j)
  · rfl

end

end HigherToposTheory.RelativeDiskAttachment
