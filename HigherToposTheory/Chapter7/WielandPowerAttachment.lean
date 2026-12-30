module

public import HigherToposTheory.Chapter1.AttachmentHomotopyInvariance
public import HigherToposTheory.Chapter1.SphereClassExtension
import Mathlib.Topology.Category.TopCat.ULift
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # The sphere power attachment for Wieland's coefficient

The space in this construction is the topological pushout of a closed
three-ball along the sphere power map. Its extension property concerns
the ordinary based homotopy group in degree two. For the Moore-space example in
[HTT Warning 7.2.2.31, printed p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
this gives the attaching relation and the image of bottom restriction. The
integral homology computation and the coefficient-space hypotheses remain separate.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped Topology

namespace HigherToposTheory.WielandPowerAttachment

noncomputable section
universe u

/-- A map on the bottom of a small attachment extends if and only if its
boundary composite extends over the cell. The target may live in a larger universe. -/
private theorem extends_iff {A B X : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] {Y : Type u} [TopologicalSpace Y]
    (i : C(A, B)) (d : C(A, X)) (f : C(X, Y)) :
    (∃ F : C(AttachmentHomotopy.PO i d, Y), F.comp (AttachmentHomotopy.left i d) = f) ↔
      ∃ g : C(B, Y), g.comp i = f.comp d := by
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.comp (AttachmentHomotopy.right i d), ContinuousMap.ext fun a ↦ ?_⟩
    exact congrArg F (AttachmentHomotopy.seam i d a).symm
  · rintro ⟨g, hg⟩
    let L := TopCat.uliftFunctor.{u,0}
    let P := (IsPushout.of_hasPushout (TopCat.ofHom d) (TopCat.ofHom i)).map L
    let l : L.obj (TopCat.of X) ⟶ TopCat.of Y :=
      TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)
    let r : L.obj (TopCat.of B) ⟶ TopCat.of Y :=
      TopCat.ofHom (g.comp ⟨ULift.down, continuous_uliftDown⟩)
    have w : L.map (TopCat.ofHom d) ≫ l = L.map (TopCat.ofHom i) ≫ r := by
      ext a
      exact (DFunLike.congr_fun hg ((TopCat.of A).uliftFunctorObjHomeo.symm a)).symm
    refine ⟨(P.desc l r w).hom.comp ⟨ULift.up, continuous_uliftUp⟩,
      ContinuousMap.ext fun x ↦ ?_⟩
    exact ConcreteCategory.congr_hom (P.inl_desc l r w) ((TopCat.of X).uliftFunctorObjHomeo x)

/-- The chosen point of the Euclidean two-sphere. -/
def pole : EuclideanSphere 2 :=
  ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩

/-- Attach the Euclidean closed three-ball by the k-fold sphere power map. -/
abbrev space (k : ℕ) : TopCat.{0} :=
  AttachmentHomotopy.PO (SphereExtendsToBall.sphereInclusion 2) (SpherePower.powerMap pole k)

/-- Inclusion of the bottom sphere. -/
abbrev bottom (k : ℕ) : C(EuclideanSphere 2, space k) :=
  AttachmentHomotopy.left (SphereExtendsToBall.sphereInclusion 2) (SpherePower.powerMap pole k)

/-- Characteristic map of the three-cell. -/
abbrev cell (k : ℕ) :=
  AttachmentHomotopy.right (SphereExtendsToBall.sphereInclusion 2) (SpherePower.powerMap pole k)

theorem attaching_square (k : ℕ) :
    (bottom k).comp (SpherePower.powerMap pole k) =
      (cell k).comp (SphereExtendsToBall.sphereInclusion 2) :=
  ContinuousMap.ext (AttachmentHomotopy.seam _ _)

/-- A bottom-sphere map extends over the attachment precisely when its
specified based class is annihilated by k. -/
theorem extends_iff_pow_eq_one (k : ℕ) {Y : Type u} [TopologicalSpace Y] {y : Y}
    (f : C(EuclideanSphere 2, Y)) (hf : f pole = y) :
    (∃ F : C(space k, Y), F.comp (bottom k) = f) ↔ SpherePower.classAt pole f hf ^ k = 1 := by
  rw [extends_iff, ← SpherePower.classAt_comp_powerMap pole k f hf]
  exact (SpherePower.classAt_eq_one_iff_extends pole _ _).symm

/-- The attaching relation on the class of the actual bottom inclusion. -/
theorem bottomClass_pow (k : ℕ) :
    SpherePower.classAt pole (bottom k) rfl ^ k = 1 :=
  (extends_iff_pow_eq_one k (bottom k) rfl).1 ⟨ContinuousMap.id _, rfl⟩

/-- The image of restriction of based maps on the attachment consists of
exactly the k-annihilated classes in the second homotopy group. -/
theorem exists_restriction_iff (k : ℕ) {Y : Type u} [TopologicalSpace Y] {y : Y} (a : π_ 2 Y y) :
    (∃ (F : C(space k, Y)) (h : F (bottom k pole) = y),
      SpherePower.classAt pole (F.comp (bottom k)) h = a) ↔ a ^ k = 1 := by
  constructor
  · rintro ⟨F, h, rfl⟩
    exact (extends_iff_pow_eq_one k _ h).1 ⟨F, rfl⟩
  · intro ha
    obtain ⟨f, hf, rfl⟩ := SpherePower.exists_classAt pole a
    obtain ⟨F, rfl⟩ := (extends_iff_pow_eq_one k f hf).2 ha
    exact ⟨F, hf, rfl⟩

end
end HigherToposTheory.WielandPowerAttachment
