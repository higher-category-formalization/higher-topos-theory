module

public import HigherToposTheory.Chapter1.FiniteCWSimplicialModels
public import HigherToposTheory.Chapter1.RealizedSimplexBoundary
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

/-- The characteristic disk of one new cell, with its given attaching map into the old stage. -/
def characteristicDisk (j : J) : RealizedRelativeDisk (Arrow.mk (oldIn disks)) n :=
  Arrow.homMk (disks j).left (TopCat.ofHom (cell disks j)) (by
    apply ConcreteCategory.hom_ext
    intro x
    exact FiniteCellAssembly.FiniteFamily.rel (inclusion n) (fun j ↦ (disks j).left.hom) j x)

@[simp]
theorem characteristicDisk_left (j : J) : (characteristicDisk disks j).left = (disks j).left := by
  unfold characteristicDisk
  rfl

@[simp]
theorem characteristicDisk_right (j : J) : (characteristicDisk disks j).right = TopCat.ofHom
    (cell disks j) := by
  unfold characteristicDisk
  rfl

/-- The characteristic disk gives a morphism from the simplicial disk pair to the
singular pair of the attachment and its old-stage image. -/
def characteristicSingularPairMap (j : J) :
    simplexDiskPair n ⟶ singularSubsetPair (Set.range (oldIn disks)) := by
  let q := characteristicDisk disks j
  let T := TopCat.of (Set.range (oldIn disks))
  let i : T ⟶ attachment disks := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let b : X ⟶ T := TopCat.ofHom ⟨fun x ↦ ⟨oldIn disks x, ⟨x, rfl⟩⟩,
    (oldIn disks).hom.continuous.subtype_mk _⟩
  have hbi : b ≫ i = oldIn disks := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  let l : SSet.toTop.obj (simplexDiskPair.{u} n).left ⟶ X := q.left
  let r : SSet.toTop.obj (simplexDiskPair.{u} n).right ⟶ attachment disks := q.right
  have h : (l ≫ b) ≫ i = SSet.toTop.map (simplexDiskPair n).hom ≫ r := by
    rw [Category.assoc, hbi]
    exact Arrow.w q
  refine SSetPair.homMk (sSetTopAdj.homEquiv _ _ (l ≫ b)) (sSetTopAdj.homEquiv _ _ r) ?_
  change sSetTopAdj.homEquiv _ _ (l ≫ b) ≫ TopCat.toSSet.map i =
    (simplexDiskPair n).hom ≫ sSetTopAdj.homEquiv _ _ r
  exact (sSetTopAdj.homEquiv_naturality_left_square (simplexDiskPair n).hom r (l ≫ b) i
    h.symm).symm

@[simp]
theorem characteristicSingularPairMap_right (j : J) :
    (characteristicSingularPairMap disks j).right =
      sSetTopAdj.homEquiv _ _ (TopCat.ofHom (cell disks j)) := by
  unfold characteristicSingularPairMap
  change sSetTopAdj.homEquiv (simplexDiskPair n).right (attachment disks)
    (characteristicDisk disks j).right = _
  exact congrArg (sSetTopAdj.homEquiv (simplexDiskPair n).right (attachment disks))
    (characteristicDisk_right disks j)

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

open HomotopicalAlgebra in
open scoped TopCat in
set_option backward.isDefEq.respectTransparency false in
/-- The actual Book pushout, reindexed along its realized simplex boundary arrow. -/
def actualDiskAttachment [Finite J] :
    AttachCells.{u} (TopCat.RelativeCWComplex.basicCell n) (oldIn disks) := by
  let c : AttachCells.{u} (fun _ : Unit => toTop.map (simplexDiskPair.{u} n).hom) (oldIn disks) :=
    { ι := J
      π := fun _ => ()
      cofan₁ := TopCat.sigmaCofan _
      cofan₂ := TopCat.sigmaCofan _
      isColimit₁ := TopCat.sigmaCofanIsColimit _
      isColimit₂ := TopCat.sigmaCofanIsColimit _
      m := TopCat.ofHom (FiniteFamily.sigInc (J := J) (inclusion n))
      hm := fun _ => by apply ConcreteCategory.hom_ext; intro x; rfl
      g₁ := TopCat.ofHom (FiniteFamily.sigMap (fun j => (disks j).left.hom))
      g₂ := pushout.inr _ _
      isPushout := (stage disks).square.flip }
  exact c.reindexCellTypes (TopCat.RelativeCWComplex.basicCell n) id
    (fun _ => RealizedSimplex.boundaryArrowIso n)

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
