module

public import HigherToposTheory.Chapter1.FiniteCellAssembly
public import HigherToposTheory.Chapter1.DiskHomotopyExtension
public import HigherToposTheory.Chapter1.RealizedCWComplexes
public import HigherToposTheory.Chapter1.ClassicalCWSkeleta
public import HigherToposTheory.Chapter1.ClassicalCWAttachments
import all HigherToposTheory.Chapter1.ClassicalCWAttachments
public import HigherToposTheory.Chapter1.SingularEvaluationComparison
public import HigherToposTheory.Chapter1.HomotopyGroupBasepointPaths
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Finite simplicial models of finite CW complexes

This module proves the converse direction of
[HTT Example 1.2.14.2, p. 49](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=67):
every finite CW complex — whether presented classically via Mathlib's `CWComplex`
and `RelCWComplex.Finite`, or categorically via `TopCat.CWComplex` with finitely
many cells — is homotopy equivalent to the geometric realization of a finite
simplicial set (specifically, the nerve of a finite partial order).

Combined with the forward direction `realizationCW` / `finite_realizationCWCells`,
this yields:
* `exists_finite_simplicialModel_of_classicalCW`: every classical finite CW complex
  has a finite simplicial model up to homotopy equivalence.
* `exists_finite_simplicialModel_of_cwComplex`: every abstract `TopCat.CWComplex`
  with finitely many cells has a finite simplicial model up to homotopy equivalence.
* `homotopyEquiv_finite_realization_iff_finite_cwComplex`: a space is homotopy
  equivalent to the realization of a finite simplicial set if and only if it is
  homotopy equivalent to a finite `TopCat.CWComplex`.
* `exists_finite_geometricWeakEquivalence_toSSet_of_classicalCW` and
  `exists_finite_geometricWeakEquivalence_toSSet_of_cwComplex`: the adjoint map
  `K ⟶ TopCat.toSSet.obj X` from the finite model `K` is a geometric weak equivalence.
* `FiniteGraph.originalGraph_finiteModel`: direct homeomorphic finite simplicial
  model for arbitrary finite graphs (including loops and parallel edges).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SSet Convexity Metric Set Topology
open scoped Simplicial ENat TopCat Classical

universe u

namespace HigherToposTheory
namespace FiniteCWSimplicialModels

open AttachmentHomotopy FinitePosetAttachment PosetRealizationGeometry
open FiniteSimplicialApproximation StarRealization FiniteCellAssembly

noncomputable section

section EuclideanMark

/-- Coordinate-lifting isometry between `Fin n → ℝ` and `ULift.{u} (Fin n) → ℝ`. -/
def uliftCoord (n : ℕ) : (Fin n → ℝ) ≃ₜ (ULift.{u} (Fin n) → ℝ) where
  toFun f i := f i.down
  invFun g i := g (ULift.up i)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i => continuous_apply i.down
  continuous_invFun := continuous_pi fun i => continuous_apply (ULift.up i)

theorem dist_uliftCoord_zero (n : ℕ) (x : Fin n → ℝ) :
    dist (uliftCoord.{u} n x) 0 = dist x 0 := by
  apply le_antisymm
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist x 0 i.down
  · rw [dist_pi_le_iff dist_nonneg]
    intro i
    exact dist_le_pi_dist (uliftCoord.{u} n x) 0 (ULift.up i)

/-- Ambient homeomorphism carrying the Euclidean `n`-disk and `(n - 1)`-sphere
to the `l_∞` unit disk and sphere on `ULift.{u} (Fin n)`. -/
def euclideanToLInf (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₜ (ULift.{u} (Fin n) → ℝ) :=
  (classicalCWDiskChart n).trans (uliftCoord.{u} n)

theorem euclideanToLInf_image_closedBall (n : ℕ) :
    euclideanToLInf.{u} n '' closedBall 0 1 = ConePair.Disk (ULift.{u} (Fin n)) := by
  change (uliftCoord.{u} n ∘ classicalCWDiskChart n) '' closedBall 0 1 = _
  rw [Set.image_comp, classicalCWDiskChart_image_closedBall]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_closedBall, dist_uliftCoord_zero]
    exact mem_closedBall.mp hx
  · intro hy
    refine ⟨(uliftCoord.{u} n).symm y, ?_, (uliftCoord.{u} n).apply_symm_apply y⟩
    rw [mem_closedBall, ← dist_uliftCoord_zero.{u}, (uliftCoord.{u} n).apply_symm_apply]
    exact mem_closedBall.mp hy

theorem euclideanToLInf_image_sphere (n : ℕ) :
    euclideanToLInf.{u} n '' sphere 0 1 = ConePair.Sphere (ULift.{u} (Fin n)) := by
  change (uliftCoord.{u} n ∘ classicalCWDiskChart n) '' sphere 0 1 = _
  rw [Set.image_comp, classicalCWDiskChart_image_sphere]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_sphere, dist_uliftCoord_zero]
    exact mem_sphere.mp hx
  · intro hy
    refine ⟨(uliftCoord.{u} n).symm y, ?_, (uliftCoord.{u} n).apply_symm_apply y⟩
    rw [mem_sphere, ← dist_uliftCoord_zero.{u}, (uliftCoord.{u} n).apply_symm_apply]
    exact mem_sphere.mp hy

/-- Homeomorphism identifying the `TopCat` Euclidean sphere `∂𝔻 n` with `ConePair.Sphere`. -/
def euclideanSphereHomeo (n : ℕ) :
    (∂𝔻 n : TopCat.{u}) ≃ₜ ConePair.Sphere (ULift.{u} (Fin n)) :=
  Homeomorph.ulift.trans
    (restrictChart (euclideanToLInf.{u} n) (sphere 0 1) _ (euclideanToLInf_image_sphere n))

/-- Homeomorphism identifying the `TopCat` Euclidean disk `𝔻 n` with `ConePair.Disk`. -/
def euclideanDiskHomeo (n : ℕ) :
    (𝔻 n : TopCat.{u}) ≃ₜ ConePair.Disk (ULift.{u} (Fin n)) :=
  Homeomorph.ulift.trans
    (restrictChart (euclideanToLInf.{u} n) (closedBall 0 1) _ (euclideanToLInf_image_closedBall n))

theorem euclideanPair_comm (n : ℕ) (a : (∂𝔻 n : TopCat.{u})) :
    euclideanDiskHomeo.{u} n (TopCat.diskBoundaryInclusion n a) =
      sphInc (euclideanSphereHomeo.{u} n a) :=
  pair_square_ulift (euclideanToLInf.{u} n) (euclideanToLInf_image_sphere n)
    (euclideanToLInf_image_closedBall n) sphere_subset_closedBall sphere_subset_closedBall a

/-- Homotopy extension property for the `l_∞` sphere inclusion, supplied by `DiskHomotopyExtension`. -/
theorem lInfSphere_hep (E : Type u) [Fintype E] : HEP (sphInc (E := E)) :=
  fun _ b h h0 => closedBall_sphere_homotopyExtension (E := E → ℝ) b h h0

/-- Universe-lifting homeomorphism on standard simplex boundaries. -/
def stdSimplexBoundaryULift (n : ℕ) :
    {w : StdSimplex ℝ (ULift.{u} (Fin (n + 1))) // ∃ j, w.weights j = 0} ≃ₜ
      RealizedSimplex.boundaryPoints n where
  toFun w := ⟨w.val.map ULift.down, (RealizedSimplex.mem_boundaryPoints _).2 <| by
    obtain ⟨j, hj⟩ := w.property
    refine ⟨j.down, ?_⟩
    change Finsupp.mapDomain ULift.down w.val.weights j.down = 0
    rw [Finsupp.mapDomain_apply_of_injective ULift.down_injective]
    exact hj⟩
  invFun w := ⟨w.val.map ULift.up, by
    obtain ⟨j, hj⟩ := (RealizedSimplex.mem_boundaryPoints _).1 w.property
    refine ⟨ULift.up j, ?_⟩
    change Finsupp.mapDomain ULift.up w.val.weights (ULift.up j) = 0
    rw [Finsupp.mapDomain_apply_of_injective ULift.up_injective]
    exact hj⟩
  left_inv w := by
    apply Subtype.ext
    change (w.val.map ULift.down).map ULift.up = w.val
    rw [StdSimplex.map_map]
    exact StdSimplex.map_id w.val
  right_inv w := by
    apply Subtype.ext
    change (w.val.map ULift.up).map ULift.down = w.val
    rw [StdSimplex.map_map]
    exact StdSimplex.map_id w.val
  continuous_toFun :=
    ((StdSimplex.continuous_map ℝ ULift.down).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((StdSimplex.continuous_map ℝ ULift.up).comp continuous_subtype_val).subtype_mk _

/-- Explicit finite simplicial triangulation of `ConePair.Sphere (ULift (Fin (k + 1)))`
via the proper boundary faces of `Δ[k + 1]`. -/
def sphereTriangulation (k : ℕ) :
    Realize (proper (ULift.{u} (Fin (k + 2)))) ≃ₜ ConePair.Sphere (ULift.{u} (Fin (k + 1))) :=
  (properBoundary (ULift.{u} (Fin (k + 2)))).trans
    ((stdSimplexBoundaryULift (k + 1)).trans
      ((RealizedSimplex.boundaryHomeo.{u} (k + 1)).symm.trans
        ((RealizedSimplex.sphereHomeo.{u} (k + 1)).trans
          (euclideanSphereHomeo.{u} (k + 1)))))

theorem sphere_nonempty_succ (k : ℕ) :
    Nonempty (ConePair.Sphere (ULift.{u} (Fin (k + 1)))) := by
  refine ⟨⟨fun _ => 1, ?_⟩⟩
  rw [mem_sphere]
  apply le_antisymm
  · exact (dist_pi_le_iff zero_le_one).2 (fun _ => by simp)
  · have h := dist_le_pi_dist (fun _ : ULift.{u} (Fin (k + 1)) => (1 : ℝ)) 0 (ULift.up 0)
    change dist (1 : ℝ) 0 ≤ dist (fun _ : ULift.{u} (Fin (k + 1)) => (1 : ℝ)) 0 at h
    rwa [Real.dist_eq, sub_zero, abs_one] at h

/-- Concrete geometric mark for any attachment stage whose attaching pair is
`TopCat.diskBoundaryInclusion n : ∂𝔻 n ⟶ 𝔻 n`. -/
def euclideanDiskMark {X Z : TopCat.{u}} (n : ℕ) (S : Stage X Z)
    (hB : S.Boundary = (∂𝔻 n : TopCat.{u})) (hD : S.Ball = (𝔻 n : TopCat.{u}))
    (hInc : HEq S.inclusion (TopCat.diskBoundaryInclusion n).hom) : Mark S := by
  cases S with
  | mk I finiteI Boundary Ball inclusion attach oldIn sheetsIn square =>
    dsimp only at hB hD hInc
    subst hB hD
    cases hInc
    exact
      { Coordinates := ULift.{u} (Fin n)
        coordinatesFintype := inferInstance
        sphere := euclideanSphereHomeo.{u} n
        ball := euclideanDiskHomeo.{u} n
        pair := euclideanPair_comm.{u} n
        extensionProperty := lInfSphere_hep (ULift.{u} (Fin n))
        source := match n with
          | 0 => Or.inl inferInstance
          | k + 1 => Or.inr ⟨sphere_nonempty_succ k, ULift.{u} (Fin (k + 2)),
              inferInstance, inferInstance, proper _, ⟨sphereTriangulation k⟩⟩ }

end EuclideanMark

section ClassicalCW

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
  [RelCWComplex.Finite (Set.univ : Set X)]

abbrev classicalCWCells (k : ℕ) := RelCWComplex.cell (Set.univ : Set X) k
abbrev sk (k : ℕ) : TopCat.{u} := TopCat.of (classicalCWSkeleton X k)

theorem classicalCW_terminal_stage :
    ∃ n, ∀ N ≥ n, classicalCWSkeleton X N = Set.univ := by
  apply terminal (J := classicalCWCells X) (fun k j => CWComplex.openCell k j) (classicalCWSkeleton X)
  · intro x
    have hx : x ∈ ⋃ (k : ℕ) (j : classicalCWCells X k), CWComplex.openCell k j := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact Set.mem_univ x
    simpa only [Set.mem_iUnion] using hx
  · intro k j
    change CWComplex.openCell k j ⊆
      (CWComplex.skeletonLT (Set.univ : Set X) ((k + 1 : ℕ) : ℕ∞) : Set X)
    simpa only [Nat.cast_add, Nat.cast_one] using CWComplex.openCell_subset_skeletonLT k j
  · exact fun _ _ h => classicalCWSkeleton_mono X h
  · exact RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := (Set.univ : Set X))

omit [RelCWComplex.Finite (Set.univ : Set X)] in
theorem classicalCW_zero_empty : IsEmpty (sk X 0) := by
  change IsEmpty ↥(CWComplex.skeletonLT (Set.univ : Set X) 0 : Set X)
  rw [CWComplex.skeletonLT_zero_eq_empty]
  infer_instance

omit [RelCWComplex.Finite (Set.univ : Set X)] in
theorem classicalCWStage_square (n : ℕ) :
    IsPushout (TopCat.ofHom (FiniteFamily.sigInc (J := classicalCWCells X n)
        (TopCat.diskBoundaryInclusion n).hom))
      (TopCat.ofHom (FiniteFamily.sigMap (sheet (classicalCWAttachBoundary X n))))
      (classicalCWDisksToSkeleton X n) (classicalCWNextSkeletonInclusion X n) :=
  actual_square (TopCat.diskBoundaryInclusion n).hom
    (classicalCWAttachment_isPushout X n) (fun _ _ => rfl)

def classicalCWStage (n : ℕ) : Stage (sk X n) (sk X (n + 1)) where
  I := classicalCWCells X n
  finiteI := RelCWComplex.FiniteType.finite_cell (C := (Set.univ : Set X)) n
  Boundary := ∂𝔻 n
  Ball := 𝔻 n
  inclusion := (TopCat.diskBoundaryInclusion n).hom
  attach := sheet (classicalCWAttachBoundary X n)
  oldIn := classicalCWNextSkeletonInclusion X n
  sheetsIn := classicalCWDisksToSkeleton X n
  square := classicalCWStage_square X n

/-- Every classical finite CW complex is homotopy equivalent to the realization
of the nerve of a finite partial order. -/
theorem exists_finite_poset_model_of_classicalCW : Model (TopCat.of X) := by
  obtain ⟨n, hn⟩ := classicalCW_terminal_stage X
  let _ : IsEmpty (sk X 0) := classicalCW_zero_empty X
  exact model_transfer (terminalHomeo (hn n le_rfl))
    (model_presentation n (sk X) (fun k _ => classicalCWStage X k)
      (fun k _ => euclideanDiskMark k (classicalCWStage X k) rfl rfl HEq.rfl))

/-- Converse of HTT Example 1.2.14.2 for classical finite CW complexes:
every Hausdorff space equipped with a classical finite CW structure is homotopy
equivalent to the geometric realization of a finite simplicial set. -/
theorem exists_finite_simplicialModel_of_classicalCW :
    ∃ K : SSet.{u}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv |K| X) :=
  finite_simplicialModel_of_model (exists_finite_poset_model_of_classicalCW X)

end ClassicalCW

section AbstractCW

private theorem isEmpty_initial : IsEmpty (⊥_ TopCat.{u}) :=
  ⟨fun x => (initial.to (TopCat.of PEmpty.{u + 1}) x).elim⟩

private def cwComplexStage {X : TopCat.{u}} (c : TopCat.CWComplex X) [Finite c.Cells] (n : ℕ) :
    Stage (c.F.obj n) (c.F.obj (n + 1)) := by
  let a := c.attachCells n (not_isMax n)
  have hFin : Finite a.ι :=
    Finite.of_injective (f := fun k : a.ι => ({ j := n, hj := not_isMax n, k := k } : c.Cells))
      (fun _ _ h => by cases h; rfl)
  let c₁ := TopCat.sigmaCofan (fun _ : a.ι => (∂𝔻 n : TopCat.{u}))
  let c₂ := TopCat.sigmaCofan (fun _ : a.ι => (𝔻 n : TopCat.{u}))
  let e₁ : a.cofan₁.pt ≅ c₁.pt :=
    a.isColimit₁.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit _)
  let e₂ : a.cofan₂.pt ≅ c₂.pt :=
    a.isColimit₂.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit _)
  have hm : e₁.inv ≫ a.m ≫ e₂.hom =
      (TopCat.ofHom (FiniteFamily.sigInc (J := a.ι) (TopCat.diskBoundaryInclusion n).hom) :
        c₁.pt ⟶ c₂.pt) := by
    apply (TopCat.sigmaCofanIsColimit (fun _ : a.ι => (∂𝔻 n : TopCat.{u}))).hom_ext
    rintro ⟨k⟩
    have h1 : c₁.ι.app ⟨k⟩ ≫ e₁.inv = a.cofan₁.ι.app ⟨k⟩ :=
      a.isColimit₁.comp_coconePointUniqueUpToIso_inv (TopCat.sigmaCofanIsColimit _) ⟨k⟩
    have h2 : a.cofan₂.ι.app ⟨k⟩ ≫ e₂.hom = c₂.ι.app ⟨k⟩ :=
      a.isColimit₂.comp_coconePointUniqueUpToIso_hom (TopCat.sigmaCofanIsColimit _) ⟨k⟩
    have hhm : a.cofan₁.ι.app ⟨k⟩ ≫ a.m = TopCat.diskBoundaryInclusion n ≫ a.cofan₂.ι.app ⟨k⟩ :=
      a.hm k
    rw [← Category.assoc, ← Category.assoc, h1, hhm, Category.assoc, h2]
    ext x
    rfl
  have hsq : IsPushout (e₁.inv ≫ a.m ≫ e₂.hom) (e₁.inv ≫ a.g₁) (e₂.inv ≫ a.g₂)
      (c.F.map (homOfLE (Nat.le_succ n))) := by
    refine a.isPushout.flip.of_iso e₁ e₂ (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · simp
    · simp
    · simp
    · simp
  have hsq' : IsPushout
      (TopCat.ofHom (FiniteFamily.sigInc (J := a.ι) (TopCat.diskBoundaryInclusion n).hom))
      (TopCat.ofHom (FiniteFamily.sigMap (sheet (e₁.inv ≫ a.g₁))))
      (e₂.inv ≫ a.g₂) (c.F.map (homOfLE (Nat.le_succ n))) := by
    rw [hm] at hsq
    exact actual_square (TopCat.diskBoundaryInclusion n).hom hsq (fun _ _ => rfl)
  exact
    { I := a.ι
      finiteI := hFin
      Boundary := ∂𝔻 n
      Ball := 𝔻 n
      inclusion := (TopCat.diskBoundaryInclusion n).hom
      attach := sheet (e₁.inv ≫ a.g₁)
      oldIn := c.F.map (homOfLE (Nat.le_succ n))
      sheetsIn := e₂.inv ≫ a.g₂
      square := hsq' }

private theorem isIso_step_of_isEmpty {X : TopCat.{u}} (c : TopCat.CWComplex X) (k : ℕ)
    (hk : IsEmpty (c.attachCells k (not_isMax k)).ι) :
    IsIso (c.F.map (homOfLE (Nat.le_succ k))) := by
  let a := c.attachCells k (not_isMax k)
  let e₁ : a.cofan₁.pt ≅ TopCat.of (Σ _ : a.ι, (∂𝔻 k : TopCat.{u})) :=
    a.isColimit₁.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit _)
  let e₂ : a.cofan₂.pt ≅ TopCat.of (Σ _ : a.ι, (𝔻 k : TopCat.{u})) :=
    a.isColimit₂.coconePointUniqueUpToIso (TopCat.sigmaCofanIsColimit _)
  have h1 : IsEmpty (TopCat.of (Σ _ : a.ι, (∂𝔻 k : TopCat.{u}))) := ⟨fun z => hk.false z.1⟩
  have h2 : IsEmpty (TopCat.of (Σ _ : a.ι, (𝔻 k : TopCat.{u}))) := ⟨fun z => hk.false z.1⟩
  have hm : IsIso a.m := by
    let invM : a.cofan₂.pt ⟶ a.cofan₁.pt :=
      e₂.hom ≫ TopCat.ofHom ⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩ ≫ e₁.inv
    refine ⟨invM, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext; intro x; exact isEmptyElim (e₁.hom x)
    · apply ConcreteCategory.hom_ext; intro y; exact isEmptyElim (e₂.hom y)
  have hpush : IsPushout a.g₁ a.m (c.F.map (homOfLE (Order.le_succ k))) a.g₂ := a.isPushout
  let invF : c.F.obj (Order.succ k) ⟶ c.F.obj k :=
    hpush.desc (𝟙 _) (inv a.m ≫ a.g₁) (by simp)
  change IsIso (c.F.map (homOfLE (Order.le_succ k)))
  refine ⟨invF, ?_, ?_⟩
  · exact hpush.inl_desc _ _ _
  · apply hpush.hom_ext
    · rw [← Category.assoc, hpush.inl_desc, Category.id_comp, Category.comp_id]
    · rw [← Category.assoc, hpush.inr_desc, Category.assoc, hpush.w,
        ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]

private theorem isIso_incl_of_eventually_isEmpty {X : TopCat.{u}} (c : TopCat.CWComplex X) (N : ℕ)
    (hN : ∀ k ≥ N, IsEmpty (c.attachCells k (not_isMax k)).ι) :
    IsIso (c.incl.app N) := by
  have hStep : ∀ k ≥ N, IsIso (c.F.map (homOfLE (Nat.le_succ k))) :=
    fun k hk => isIso_step_of_isEmpty c k (hN k hk)
  have hGe : ∀ m (hm : N ≤ m), IsIso (c.F.map (homOfLE hm)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      have heq : homOfLE (le_refl N) = 𝟙 N := rfl
      rw [heq, CategoryTheory.Functor.map_id]
      infer_instance
    | succ k hk ih =>
      have hcomp : homOfLE (Nat.le_succ_of_le hk) = homOfLE hk ≫ homOfLE (Nat.le_succ k) := rfl
      rw [hcomp, CategoryTheory.Functor.map_comp]
      have _ := ih
      have _ := hStep k hk
      infer_instance
  let coc : Cocone c.F :=
    { pt := c.F.obj N
      ι :=
        { app := fun m =>
            if h : m ≤ N then c.F.map (homOfLE h)
            else @inv _ _ _ _ (c.F.map (homOfLE (le_of_not_ge h))) (hGe m (le_of_not_ge h))
          naturality := fun m₁ m₂ f => by
            dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
            rw [Category.comp_id]
            have h12 : m₁ ≤ m₂ := leOfHom f
            by_cases h₂ : m₂ ≤ N
            · have h₁ : m₁ ≤ N := h12.trans h₂
              rw [dite_eq_left h₂, dite_eq_left h₁, ← CategoryTheory.Functor.map_comp]
              rfl
            · rw [dite_eq_right h₂]
              have _ := hGe m₂ (le_of_not_ge h₂)
              by_cases h₁ : m₁ ≤ N
              · rw [dite_eq_left h₁]
                rw [IsIso.comp_inv_eq]
                rw [← CategoryTheory.Functor.map_comp]
                rfl
              · rw [dite_eq_right h₁]
                have _ := hGe m₁ (le_of_not_ge h₁)
                rw [IsIso.comp_inv_eq, IsIso.eq_inv_comp, ← CategoryTheory.Functor.map_comp]
                rfl } }
  let g : X ⟶ c.F.obj N := c.isColimit.desc coc
  refine ⟨g, ?_, ?_⟩
  · have h := c.isColimit.fac coc N
    change c.incl.app N ≫ g = coc.ι.app N at h
    rw [h]
    simp [coc]
  · apply c.isColimit.hom_ext
    intro m
    dsimp only [Functor.const_obj_obj]
    rw [Category.comp_id, ← Category.assoc]
    have hfac : c.incl.app m ≫ g = coc.ι.app m := c.isColimit.fac coc m
    rw [hfac]
    by_cases hm : m ≤ N
    · simp only [coc, dite_eq_left hm]
      exact c.incl.naturality (homOfLE hm)
    · simp only [coc, dite_eq_right hm]
      have _ := hGe m (le_of_not_ge hm)
      rw [IsIso.inv_comp_eq]
      exact (c.incl.naturality (homOfLE (le_of_not_ge hm))).symm

/-- Every abstract `TopCat.CWComplex` with finitely many cells is homotopy equivalent
to the realization of the nerve of a finite partial order. -/
theorem exists_finite_poset_model_of_cwComplex {X : TopCat.{u}} (c : TopCat.CWComplex X)
    [Finite c.Cells] : Model X := by
  let _ : Fintype c.Cells := Fintype.ofFinite _
  let N : ℕ := (Finset.univ.image (fun γ : c.Cells => γ.j)).sup id + 1
  have hN : ∀ k ≥ N, IsEmpty (c.attachCells k (not_isMax k)).ι := by
    intro k hk
    refine ⟨fun i => ?_⟩
    let γ : c.Cells := ⟨k, not_isMax k, i⟩
    have hle : k ≤ (Finset.univ.image (fun γ : c.Cells => γ.j)).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ γ))
    omega
  have _ : IsIso (c.incl.app N) := isIso_incl_of_eventually_isEmpty c N hN
  let _ : IsEmpty (c.F.obj 0) :=
    ⟨fun x => (isEmpty_initial.{u}).false (c.isoBot.hom x)⟩
  have hMod : Model (c.F.obj N) :=
    model_presentation N (c.F.obj) (fun k _ => cwComplexStage c k)
      (fun k _ => euclideanDiskMark k (cwComplexStage c k) rfl rfl HEq.rfl)
  exact model_transfer (TopCat.homeoOfIso (asIso (c.incl.app N))) hMod

/-- Exact converse to `realizationCW` / `finite_realizationCWCells`:
every `TopCat.CWComplex` with finitely many cells is homotopy equivalent to the
geometric realization of a finite simplicial set. -/
theorem exists_finite_simplicialModel_of_cwComplex {X : TopCat.{u}} (c : TopCat.CWComplex X)
    [Finite c.Cells] :
    ∃ K : SSet.{u}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv |K| X) :=
  finite_simplicialModel_of_model (exists_finite_poset_model_of_cwComplex c)

/-- Complete bi-implication of HTT Example 1.2.14.2: a topological space is homotopy
equivalent to the geometric realization of a finite simplicial set if and only if
it is homotopy equivalent to a finite CW complex. -/
theorem homotopyEquiv_finite_realization_iff_finite_cwComplex (X : TopCat.{u}) :
    (∃ K : SSet.{u}, K.Finite ∧ Nonempty (ContinuousMap.HomotopyEquiv |K| X)) ↔
      (∃ Y : TopCat.{u}, (∃ c : TopCat.CWComplex Y, Finite c.Cells) ∧
        Nonempty (ContinuousMap.HomotopyEquiv Y X)) := by
  constructor
  · rintro ⟨K, hK, ⟨e⟩⟩
    exact ⟨|K|, ⟨realizationCW K, finite_realizationCWCells K⟩, ⟨e⟩⟩
  · rintro ⟨Y, ⟨c, hc⟩, ⟨e⟩⟩
    obtain ⟨K, hK, ⟨e'⟩⟩ := exists_finite_simplicialModel_of_cwComplex c
    exact ⟨K, hK, ⟨e'.trans e⟩⟩

end AbstractCW

section GeometricWeakEquivalence

/-- From a continuous homotopy equivalence `|K| ≃ₕ X`, the adjoint simplicial map
`K ⟶ TopCat.toSSet.obj X` is a geometric weak equivalence (Quillen weak equivalence
into the singular Kan complex of `X`). -/
theorem simplicialGeometricWeakEquivalences_of_homotopyEquiv {K : SSet.{u}} {X : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv |K| X) :
    simplicialGeometricWeakEquivalences (sSetTopAdj.homEquiv K X (TopCat.ofHom e.toFun)) := by
  let f := sSetTopAdj.homEquiv K X (TopCat.ofHom e.toFun)
  have htri : (sSetTopAdj.counit.app X).hom.comp (toTop.map f).hom = e.toFun := by
    have h' : toTop.map f ≫ sSetTopAdj.counit.app X = TopCat.ofHom e.toFun :=
      (sSetTopAdj.homEquiv_counit (X := K) (Y := X) f).symm.trans
        ((sSetTopAdj.homEquiv K X).symm_apply_apply (TopCat.ofHom e.toFun))
    exact congrArg TopCat.Hom.hom h'
  have he : IsWeakHomotopyEquivalence e.toFun :=
    isWeakHomotopyEquivalence_of_homotopyInverse e.toFun e.invFun
      e.left_inv.some e.right_inv.some
  have hc : IsWeakHomotopyEquivalence (sSetTopAdj.counit.app X).hom :=
    singularEvaluationCounit_isWeakHomotopyEquivalence X
  change IsWeakHomotopyEquivalence (toTop.map f).hom
  exact (hc.comp_left_iff (toTop.map f).hom).mp (htri.symm ▸ he)

/-- For every simplicial set `K`, the realization–singular unit
`K ⟶ TopCat.toSSet.obj |K|` is a geometric weak equivalence into the singular Kan complex
of its realization. -/
theorem simplicialGeometricWeakEquivalences_sSetTopAdj_unit (K : SSet.{u}) :
    simplicialGeometricWeakEquivalences (sSetTopAdj.unit.app K) := by
  have h : sSetTopAdj.unit.app K =
      sSetTopAdj.homEquiv K (toTop.obj K)
        (TopCat.ofHom (ContinuousMap.HomotopyEquiv.refl |K|).toFun) := by
    rw [Adjunction.homEquiv_unit]
    change sSetTopAdj.unit.app K = sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (𝟙 (toTop.obj K))
    simp
  rw [h]
  exact simplicialGeometricWeakEquivalences_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl |K|)

/-- Every classical finite CW complex `X` admits a finite simplicial set `K` and a
geometric weak equivalence `K ⟶ TopCat.toSSet.obj (TopCat.of X)`. -/
theorem exists_finite_geometricWeakEquivalence_toSSet_of_classicalCW (X : Type u)
    [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]
    [RelCWComplex.Finite (Set.univ : Set X)] :
    ∃ K : SSet.{u}, K.Finite ∧
      ∃ f : K ⟶ TopCat.toSSet.obj (TopCat.of X), simplicialGeometricWeakEquivalences f := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_finite_simplicialModel_of_classicalCW X
  exact ⟨K, hK, sSetTopAdj.homEquiv K (TopCat.of X) (TopCat.ofHom e.toFun),
    simplicialGeometricWeakEquivalences_of_homotopyEquiv (X := TopCat.of X) e⟩

/-- Every finite `TopCat.CWComplex` `X` admits a finite simplicial set `K` and a
geometric weak equivalence `K ⟶ TopCat.toSSet.obj X`. -/
theorem exists_finite_geometricWeakEquivalence_toSSet_of_cwComplex {X : TopCat.{u}}
    (c : TopCat.CWComplex X) [Finite c.Cells] :
    ∃ K : SSet.{u}, K.Finite ∧
      ∃ f : K ⟶ TopCat.toSSet.obj X, simplicialGeometricWeakEquivalences f := by
  obtain ⟨K, hK, ⟨e⟩⟩ := exists_finite_simplicialModel_of_cwComplex c
  exact ⟨K, hK, sSetTopAdj.homEquiv K X (TopCat.ofHom e.toFun),
    simplicialGeometricWeakEquivalences_of_homotopyEquiv e⟩

end GeometricWeakEquivalence

end

namespace FiniteGraph

open SSet

noncomputable section

variable {V E : Type u} (v : E → Bool → V)

abbrev pt : SSet.{u} := Δ[0]
abbrev seg : SSet.{u} := Δ[1]

def endMap (b : Bool) : pt.{u} ⟶ seg.{u} := if b then stdSimplex.δ 0 else stdSimplex.δ 1

abbrev Verts (V : Type u) := ∐ fun _ : V => pt.{u}
abbrev Edges (E : Type u) := ∐ fun _ : E => seg.{u}
abbrev Ends (E : Type u) := ∐ fun _ : E × Bool => pt.{u}

def attach : Ends E ⟶ Verts V :=
  Sigma.desc fun t => Sigma.ι (fun _ : V => pt.{u}) (v t.1 t.2)

def bd (E : Type u) : Ends E ⟶ Edges E :=
  Sigma.desc fun t => endMap t.2 ≫ Sigma.ι (fun _ : E => seg.{u}) t.1

/-- Direct finite simplicial pushout model for a graph with vertices `V`, edges `E`,
and endpoint incidence `v : E → Bool → V` (allowing loops and parallel edges). -/
abbrev model := pushout (attach v) (bd E)

def node (a : V) : pt.{u} ⟶ model v :=
  Sigma.ι (fun _ : V => pt.{u}) a ≫ pushout.inl _ _

def edge (e : E) : seg.{u} ⟶ model v :=
  Sigma.ι (fun _ : E => seg.{u}) e ≫ pushout.inr _ _

@[simp] theorem endpoint (e : E) (b : Bool) :
    endMap b ≫ edge v e = node v (v e b) := by
  have h := congrArg (fun z => Sigma.ι (fun _ : E × Bool => pt.{u}) (e, b) ≫ z)
    (pushout.condition (f := attach v) (g := bd E))
  simpa [attach, bd, edge, node, model] using h.symm

theorem model_finite [Finite V] [Finite E] : (model v).Finite := by
  apply SSet.finite_of_isColimit (pushoutIsPushout (attach v) (bd E))
  rintro (_ | _ | _) <;> dsimp [span] <;> infer_instance

@[ext] structure SData (X : SSet.{u}) where
  nodes : V → (pt.{u} ⟶ X)
  edges : E → (seg.{u} ⟶ X)
  compat : ∀ e b, endMap b ≫ edges e = nodes (v e b)

def dataOf {X : SSet.{u}} (f : model v ⟶ X) : SData v X where
  nodes a := node v a ≫ f
  edges e := edge v e ≫ f
  compat e b := by rw [← Category.assoc, endpoint]

def descend {X : SSet.{u}} (s : SData v X) : model v ⟶ X :=
  pushout.desc (Sigma.desc s.nodes) (Sigma.desc s.edges) (by
    apply Sigma.hom_ext
    rintro ⟨e, b⟩
    simpa [attach, bd] using (s.compat e b).symm)

@[simp] theorem node_descend {X : SSet.{u}} (s : SData v X) (a : V) :
    node v a ≫ descend v s = s.nodes a := by simp [node, descend]

@[simp] theorem edge_descend {X : SSet.{u}} (s : SData v X) (e : E) :
    edge v e ≫ descend v s = s.edges e := by simp [edge, descend]

def nerveHom (X : SSet.{u}) : (model v ⟶ X) ≃ SData v X where
  toFun := dataOf v
  invFun := descend v
  left_inv f := by
    apply pushout.hom_ext <;> apply Sigma.hom_ext
    · intro a
      simpa only [dataOf, node, Category.assoc, model] using node_descend v (dataOf v f) a
    · intro e
      simpa only [dataOf, edge, Category.assoc, model] using edge_descend v (dataOf v f) e
  right_inv s := by
    apply SData.ext
    · funext a; exact node_descend v s a
    · funext e; exact edge_descend v s e

@[ext] structure TData (Y : TopCat.{u}) where
  nodes : V → (toTop.obj pt.{u} ⟶ Y)
  edges : E → (toTop.obj seg.{u} ⟶ Y)
  compat : ∀ e b, toTop.map (endMap b) ≫ edges e = nodes (v e b)

def realizeData (Y : TopCat.{u}) : SData v (TopCat.toSSet.obj Y) ≃ TData v Y where
  toFun s :=
    { nodes := fun a => (sSetTopAdj.homEquiv _ Y).symm (s.nodes a)
      edges := fun e => (sSetTopAdj.homEquiv _ Y).symm (s.edges e)
      compat := fun e b => by
        rw [← Adjunction.homEquiv_naturality_left_symm, s.compat] }
  invFun s :=
    { nodes := fun a => sSetTopAdj.homEquiv _ Y (s.nodes a)
      edges := fun e => sSetTopAdj.homEquiv _ Y (s.edges e)
      compat := fun e b => by
        rw [← Adjunction.homEquiv_naturality_left, s.compat] }
  left_inv s := by apply SData.ext <;> funext x <;> simp
  right_inv s := by apply TData.ext <;> funext x <;> simp

def realizedHom (Y : TopCat.{u}) : (toTop.obj (model v) ⟶ Y) ≃ TData v Y :=
  (sSetTopAdj.homEquiv _ _).trans ((nerveHom v _).trans (realizeData v _))

@[simp] theorem realizedHom_nodes {Y : TopCat.{u}} (f : toTop.obj (model v) ⟶ Y) (a : V) :
    (realizedHom v Y f).nodes a = toTop.map (node v a) ≫ f := by
  change (sSetTopAdj.homEquiv _ _).symm (node v a ≫ sSetTopAdj.homEquiv _ _ f) = _
  rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply]

@[simp] theorem realizedHom_edges {Y : TopCat.{u}} (f : toTop.obj (model v) ⟶ Y) (e : E) :
    (realizedHom v Y f).edges e = toTop.map (edge v e) ≫ f := by
  change (sSetTopAdj.homEquiv _ _).symm (edge v e ≫ sSetTopAdj.homEquiv _ _ f) = _
  rw [← Adjunction.homEquiv_naturality_left, Equiv.symm_apply_apply]

def endpointI (b : Bool) : TopCat.I.{u} := if b then 1 else 0

theorem realized_endMap (b : Bool) :
    toTop.map (endMap.{u} b) ≫ stdSimplex.toTopObjIsoI.hom = TopCat.const (endpointI b) := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left]
  change endMap b ≫ stdSimplex.toSSetObjI = _
  rw [sSetTopAdj_homEquiv_stdSimplex_zero]
  cases b <;> simp [endMap, endpointI]

@[ext] structure Paths (Y : TopCat.{u}) where
  points : V → Y
  paths : E → (TopCat.I.{u} ⟶ Y)
  meets : ∀ e b, paths e (endpointI b) = points (v e b)

def intervalData (Y : TopCat.{u}) : TData v Y ≃ Paths v Y where
  toFun s :=
    { points := fun a => s.nodes a default
      paths := fun e => stdSimplex.toTopObjIsoI.inv ≫ s.edges e
      meets := fun e b => by
        have h := congrArg (fun z : (toTop.obj pt.{u} ⟶ Y) => z default) (s.compat e b)
        have hd := congrArg (fun z : (toTop.obj pt.{u} ⟶ TopCat.I.{u}) => z default)
          (realized_endMap.{u} b)
        change stdSimplex.toTopObjIsoI.hom (toTop.map (endMap b) default) = endpointI b at hd
        change s.edges e (stdSimplex.toTopObjIsoI.inv (endpointI b)) = _
        rw [← hd]
        simpa using h }
  invFun s :=
    { nodes := fun a => TopCat.const (s.points a)
      edges := fun e => stdSimplex.toTopObjIsoI.hom ≫ s.paths e
      compat := fun e b => by
        rw [← Category.assoc, realized_endMap]
        apply ConcreteCategory.hom_ext
        intro x
        exact s.meets e b }
  left_inv s := by
    apply TData.ext
    · funext a
      apply ConcreteCategory.hom_ext
      intro x
      exact congrArg (s.nodes a) (Subsingleton.elim default x)
    · funext e
      change stdSimplex.toTopObjIsoI.hom ≫ stdSimplex.toTopObjIsoI.inv ≫ _ = _
      simp
  right_inv s := by
    apply Paths.ext
    · rfl
    · funext e
      change stdSimplex.toTopObjIsoI.inv ≫ stdSimplex.toTopObjIsoI.hom ≫ _ = _
      simp

def graphHom (Y : TopCat.{u}) : (toTop.obj (model v) ⟶ Y) ≃ Paths v Y :=
  (realizedHom v Y).trans (intervalData v Y)

def Paths.post {X Y : TopCat.{u}} (d : Paths v X) (g : X ⟶ Y) : Paths v Y where
  points a := g (d.points a)
  paths e := d.paths e ≫ g
  meets e b := congrArg g (d.meets e b)

@[simp] theorem Paths.post_id {Y : TopCat.{u}} (d : Paths v Y) : d.post v (𝟙 _) = d := by
  apply Paths.ext
  · rfl
  · funext e; change _ ≫ 𝟙 _ = _; simp

theorem Paths.post_comp {X Y Z : TopCat.{u}} (d : Paths v X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    d.post v (g ≫ h) = (d.post v g).post v h := by
  apply Paths.ext
  · rfl
  · funext e; change _ ≫ _ ≫ _ = (_ ≫ _) ≫ _; simp

@[simp] theorem graphHom_points {Y : TopCat.{u}} (g : toTop.obj (model v) ⟶ Y) (a : V) :
    (graphHom v Y g).points a = g (toTop.map (node v a) default) := by
  change (realizedHom v Y g).nodes a default = _
  rw [realizedHom_nodes]
  rfl

@[simp] theorem graphHom_paths {Y : TopCat.{u}} (g : toTop.obj (model v) ⟶ Y) (e : E) :
    (graphHom v Y g).paths e = stdSimplex.toTopObjIsoI.inv ≫ toTop.map (edge v e) ≫ g := by
  change _ ≫ (realizedHom v Y g).edges e = _
  rw [realizedHom_edges]

theorem graphHom_natural {Y Z : TopCat.{u}} (g : toTop.obj (model v) ⟶ Y) (h : Y ⟶ Z) :
    graphHom v Z (g ≫ h) = (graphHom v Y g).post v h := by
  apply Paths.ext
  · funext a; change _ = h ((graphHom v Y g).points a); simp
  · funext e; change _ = (graphHom v Y g).paths e ≫ h; simp

def IsGraph {X : TopCat.{u}} (d : Paths v X) : Prop :=
  ∀ Y : TopCat.{u}, Function.Bijective (fun f : X ⟶ Y => d.post v f)

def graphIso {X : TopCat.{u}} (d : Paths v X) (hd : IsGraph v d) :
    toTop.obj (model v) ≅ X := by
  let R := toTop.obj (model v)
  let a : R ⟶ X := (graphHom v X).symm d
  let t := graphHom v R (𝟙 R)
  let b := ((hd R).surjective t).choose
  have hb : d.post v b = t := ((hd R).surjective t).choose_spec
  have ha : graphHom v X a = d := (graphHom v X).apply_symm_apply d
  have hta : t.post v a = d := by
    have ht := graphHom_natural v (𝟙 R) a
    calc
      t.post v a = graphHom v X (𝟙 R ≫ a) := ht.symm
      _ = graphHom v X a := congrArg (graphHom v X) (Category.id_comp a)
      _ = d := ha
  refine ⟨a, b, ?_, ?_⟩
  · apply (graphHom v R).injective
    rw [graphHom_natural, ha]; exact hb
  · apply (hd X).injective
    change d.post v (b ≫ a) = d.post v (𝟙 X)
    rw [Paths.post_comp, hb, hta, Paths.post_id]

theorem exists_finite_model {X : TopCat.{u}} [Finite E] [Finite V] (d : Paths v X)
    (hd : IsGraph v d) : ∃ K : SSet.{u}, K.Finite ∧ Nonempty (toTop.obj K ≃ₜ X) :=
  ⟨model v, model_finite v, ⟨TopCat.homeoOfIso (graphIso v d hd)⟩⟩

abbrev TP := toTop.obj pt.{u}
abbrev TV (V : Type u) := ∐ fun _ : V => TP.{u}
abbrev TE (E : Type u) := ∐ fun _ : E => TopCat.I.{u}
abbrev TB (E : Type u) := ∐ fun _ : E × Bool => TP.{u}

def topAttach : TB E ⟶ TV V :=
  Sigma.desc fun t => Sigma.ι (fun _ : V => TP.{u}) (v t.1 t.2)

def topBd : TB E ⟶ TE E :=
  Sigma.desc fun t => TopCat.const (endpointI.{u} t.2) ≫ Sigma.ι (fun _ : E => TopCat.I.{u}) t.1

variable {X : TopCat.{u}} (i : TV V ⟶ X) (j : TE E ⟶ X)
  (sq : IsPushout (topAttach v) (topBd (E := E)) i j)

def charts : Paths v X where
  points a := i (Sigma.ι (fun _ : V => TP.{u}) a default)
  paths e := Sigma.ι (fun _ : E => TopCat.I.{u}) e ≫ j
  meets e b := by
    have h := congrArg (fun z => Sigma.ι (fun _ : E × Bool => TP.{u}) (e, b) ≫ z) sq.w.symm
    simp only [topBd, topAttach, Sigma.ι_comp_desc_assoc, Category.assoc] at h
    exact congrArg (fun z : TP.{u} ⟶ X => z default) h

theorem isGraph_of_pushout : IsGraph v (charts v i j sq) := by
  intro Y
  constructor
  · intro f g eq
    apply sq.hom_ext <;> apply Sigma.hom_ext
    · intro a; apply ConcreteCategory.hom_ext; intro t
      have e := congrArg (fun d : Paths v Y => d.points a) eq
      obtain rfl : t = default := Subsingleton.elim _ _
      exact e
    · intro k
      have e := congrArg (fun d : Paths v Y => d.paths k) eq
      simpa [Paths.post, charts, Category.assoc] using e
  · intro d
    let f : TV V ⟶ Y := Sigma.desc fun a => TopCat.const (d.points a)
    let g : TE E ⟶ Y := Sigma.desc d.paths
    have comm : topAttach v ≫ f = topBd (E := E) ≫ g := by
      apply Sigma.hom_ext; rintro ⟨e, b⟩
      simp only [topAttach, topBd, Sigma.ι_comp_desc_assoc, Category.assoc,
        f, g, Sigma.ι_comp_desc]
      apply ConcreteCategory.hom_ext; intro x
      exact (d.meets e b).symm
    let m := sq.desc f g comm
    have hv : i ≫ m = f := sq.inl_desc _ _ _
    have he : j ≫ m = g := sq.inr_desc _ _ _
    refine ⟨m, ?_⟩
    apply Paths.ext
    · funext a
      change (i ≫ m) (Sigma.ι (fun _ : V => TP.{u}) a default) = d.points a
      rw [hv]
      change (Sigma.ι (fun _ : V => TP.{u}) a ≫ f) default = _
      simp [f]
    · funext e
      change (Sigma.ι (fun _ : E => TopCat.I.{u}) e ≫ j) ≫ m = d.paths e
      rw [Category.assoc, he]; simp [g]

include sq in
/-- Any finite topological graph presented as a pushout of copies of the unit interval
onto its vertices (allowing loops and parallel edges) is homeomorphic to the
geometric realization of a finite simplicial set. -/
theorem originalGraph_finiteModel [Finite V] [Finite E] :
    ∃ K : SSet.{u}, K.Finite ∧ Nonempty (toTop.obj K ≃ₜ X) :=
  exists_finite_model v (charts v i j sq) (isGraph_of_pushout v i j sq)

theorem graphIso_on_points {X : TopCat.{u}} (d : Paths v X) (hd : IsGraph v d) (a : V) :
    (graphIso v d hd).hom (toTop.map (node v a) default) = d.points a := by
  have h := congrArg (fun z : Paths v X => z.points a) ((graphHom v X).apply_symm_apply d)
  simpa only [graphIso, graphHom_points] using h

theorem graphIso_on_intervals {X : TopCat.{u}} (d : Paths v X) (hd : IsGraph v d) (e : E) :
    stdSimplex.toTopObjIsoI.inv ≫ toTop.map (edge v e) ≫ (graphIso v d hd).hom = d.paths e := by
  have h := congrArg (fun z : Paths v X => z.paths e) ((graphHom v X).apply_symm_apply d)
  simpa only [graphIso, graphHom_paths] using h

end
end FiniteGraph

end FiniteCWSimplicialModels
end HigherToposTheory
