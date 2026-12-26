module

public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter5.RealizedRelativeDisk

/-!
# Attaching a finite family of relative disks

The boundary maps of a finite family of relative disks define an attachment stage.
The interior maps extend the original map across its pushout. The realized
standard simplex and its boundary give the geometric marking required by the
finite simplicial model construction.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace RelativeDiskAttachment

open FiniteCellAssembly FiniteCWSimplicialModels

noncomputable section

variable {X Y : TopCat.{u}} {f : X ⟶ Y} {J : Type u} {n : ℕ}
  (disks : J → RealizedRelativeDisk (Arrow.mk f) n)

/-- The realized boundary inclusion used for every cell of the batch. -/
abbrev inclusion (n : ℕ) :=
  (SSet.toTop.map (simplexDiskPair.{u} n).hom).hom

/-- The space obtained by attaching the given disks along their specified boundaries. -/
abbrev attachment : TopCat.{u} :=
  FiniteFamily.Total (inclusion n) (fun j ↦ (disks j).left.hom)

/-- The original source includes into the attachment as the old stage. -/
abbrev oldIn : X ⟶ attachment disks :=
  pushout.inl _ _

/-- The characteristic map of the new disk indexed by `j`. -/
abbrev cell (j : J) :=
  FiniteFamily.cell (inclusion n) (fun j ↦ (disks j).left.hom) j

private theorem boundary_agrees (j : J) (x : SSet.toTop.obj (simplexDiskPair.{u} n).left) :
    f ((disks j).left x) = (disks j).right (inclusion n x) :=
  ConcreteCategory.congr_hom (Arrow.w (disks j)) x

/-- The map on the source and the disk interiors glue along their prescribed boundary maps. -/
def extend : attachment disks ⟶ Y :=
  TopCat.ofHom (FiniteFamily.desc (inclusion n) (fun j ↦ (disks j).left.hom) f.hom
    (fun j ↦ (disks j).right.hom) (boundary_agrees disks))

@[reassoc (attr := simp)]
theorem oldIn_comp_extend : oldIn disks ≫ extend disks = f := by
  apply ConcreteCategory.hom_ext
  intro x
  exact FiniteFamily.desc_base (inclusion n) (fun j ↦ (disks j).left.hom)
    f.hom (fun j ↦ (disks j).right.hom) (boundary_agrees disks) x

@[simp]
theorem extend_cell (j : J) (x : SSet.toTop.obj (Δ[n] : SSet.{u})) :
    extend disks (cell disks j x) = (disks j).right x :=
  FiniteFamily.desc_cell (inclusion n) (fun j ↦ (disks j).left.hom)
    f.hom (fun j ↦ (disks j).right.hom) (boundary_agrees disks) j x

/-- The pushout of a finite family of disks is a finite attachment stage. -/
def stage [Finite J] : Stage X (attachment disks) where
  I := J
  finiteI := inferInstance
  Boundary := SSet.toTop.obj (simplexDiskPair.{u} n).left
  Ball := SSet.toTop.obj (simplexDiskPair.{u} n).right
  inclusion := inclusion n
  attach j := (disks j).left.hom
  oldIn := oldIn disks
  sheetsIn := pushout.inr _ _
  square := (IsPushout.of_hasPushout _ _).flip

/-- The simplex charts carry the boundary and interior of each disk to the marking pair. -/
def mark [Finite J] : Mark (stage disks) where
  Coordinates := ULift.{u} (Fin n)
  coordinatesFintype := inferInstance
  sphere := (RealizedSimplex.sphereHomeo.{u} n).trans (euclideanSphereHomeo.{u} n)
  ball := (RealizedSimplex.diskHomeo.{u} n).trans (euclideanDiskHomeo.{u} n)
  pair x := by
    change euclideanDiskHomeo.{u} n (RealizedSimplex.diskHomeo.{u} n
      (SSet.toTop.map (SSet.boundary n).ι x)) =
        FiniteCellAssembly.sphInc
          (euclideanSphereHomeo.{u} n (RealizedSimplex.sphereHomeo.{u} n x))
    rw [show RealizedSimplex.diskHomeo.{u} n (SSet.toTop.map (SSet.boundary n).ι x) =
        TopCat.diskBoundaryInclusion n (RealizedSimplex.sphereHomeo.{u} n x) from
      ConcreteCategory.congr_hom (RealizedSimplex.boundary_disk_square n) x]
    exact euclideanPair_comm n _
  extensionProperty := lInfSphere_hep _
  source := match n with
    | 0 => Or.inl inferInstance
    | k + 1 => Or.inr ⟨sphere_nonempty_succ k, ULift.{u} (Fin (k + 2)),
        inferInstance, inferInstance, proper _, ⟨sphereTriangulation k⟩⟩

/-- Attaching finitely many disks preserves the existence of a finite simplicial model. -/
theorem model [Finite J] (hX : Model X) : Model (attachment disks) :=
  model_stage (stage disks) (mark disks) hX

/-- If disk classes represent all relative homology classes, finite generation gives a
finite family of disks whose classes generate the group. -/
theorem exists_generating_family {P : SSetPair.{u}} (d : ℕ) (R : AddCommGrpCat.{u})
    (z : (simplexDiskPair.{u} d).homology (C := AddCommGrpCat.{u}) R d)
    [Module.Finite ℤ ((realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u}) R d)]
    (hs : Function.Surjective (fun q : RealizedRelativeDisk (realizedPairArrow P) d ↦
      SSetPair.homologyMap q.adjoint R d z)) :
    ∃ (k : ℕ) (q : Fin k → RealizedRelativeDisk (realizedPairArrow P) d),
      Submodule.span ℤ (Set.range (fun j ↦ SSetPair.homologyMap (q j).adjoint R d z)) = ⊤ := by
  obtain ⟨k, classes, hclasses⟩ := Module.Finite.exists_fin
    (R := ℤ) (M := (realizationSingularPair.obj P).homology (C := AddCommGrpCat.{u}) R d)
  choose q hq using fun j ↦ hs (classes j)
  refine ⟨k, q, ?_⟩
  rw [show (fun j ↦ SSetPair.homologyMap (q j).adjoint R d z) = classes from funext hq]
  exact hclasses

end

end RelativeDiskAttachment
end HigherToposTheory
