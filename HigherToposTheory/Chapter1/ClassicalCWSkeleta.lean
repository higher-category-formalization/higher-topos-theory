module

public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# The classical CW skeleton filtration

For a Hausdorff classical CW complex, the topology is determined by its
closed cells. Each closed cell lies in a finite-dimensional skeleton, so
the inclusions of the skeleton subspaces exhibit the space as their colimit.

This is the colimit step in the comparison with the categorical CW model
used for [HTT Remark 1.2.16.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=70).
-/

public section

open CategoryTheory Limits Set Topology
open scoped ENat

universe u

set_option autoImplicit false

namespace HigherToposTheory

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

/-- The `n`th stage consists of the cells of dimension strictly below `n`,
with the subspace topology. -/
abbrev classicalCWSkeleton (n : ℕ) : Set X :=
  CWComplex.skeletonLT (Set.univ : Set X) n

/-- Increasing the stage includes every cell of the earlier skeleton. -/
theorem classicalCWSkeleton_mono {n m : ℕ} (h : n ≤ m) :
    classicalCWSkeleton X n ⊆ classicalCWSkeleton X m :=
  CWComplex.skeletonLT_mono (by exact_mod_cast h)

/-- The diagram of classical skeleta uses the actual inclusion maps. -/
@[expose]
def classicalCWSkeletonDiagram : ℕ ⥤ TopCat.{u} where
  obj n := TopCat.of (classicalCWSkeleton X n)
  map f := TopCat.ofHom ⟨Set.inclusion (classicalCWSkeleton_mono X (leOfHom f)),
    continuous_subtype_val.subtype_mk _⟩
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

/-- The inclusions of the skeleta into the original CW space. -/
@[expose]
def classicalCWSkeletonCocone : Cocone (classicalCWSkeletonDiagram X) where
  pt := TopCat.of X
  ι :=
    { app := fun _ ↦ TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
      naturality := by intros; ext; rfl }

/-- A subset of a classical CW space is closed if its pullback to each
skeleton subspace is closed. -/
theorem classicalCW_isClosed_iff_skeleton (A : Set X) :
    IsClosed A ↔ ∀ n : ℕ, IsClosed
      ((Subtype.val : classicalCWSkeleton X n → X) ⁻¹' A) := by
  refine ⟨fun h n ↦ h.preimage continuous_subtype_val, fun h ↦ ?_⟩
  apply (CWComplex.closed Set.univ A (subset_univ A)).2
  intro n j
  have hsubset : CWComplex.closedCell n j ⊆ classicalCWSkeleton X (n + 1) := by
    change CWComplex.closedCell n j ⊆
      (CWComplex.skeletonLT (Set.univ : Set X) ((n + 1 : ℕ) : ℕ∞) : Set X)
    simpa only [Nat.cast_add, Nat.cast_one] using CWComplex.closedCell_subset_skeletonLT n j
  have hstage : IsClosed (classicalCWSkeleton X (n + 1)) := (CWComplex.skeletonLT _ _).closed
  have hclosed := hstage.isClosedEmbedding_subtypeVal.isClosedMap _ (h (n + 1))
  rw [Set.image_preimage_eq_inter_range, Subtype.range_val_subtype] at hclosed
  change IsClosed (A ∩ classicalCWSkeleton X (n + 1)) at hclosed
  simpa only [Set.inter_assoc, Set.inter_eq_right.2 hsubset] using
    hclosed.inter (CWComplex.isClosed_closedCell (i := j))

private theorem exists_mem_skeleton (x : X) : ∃ n : ℕ, x ∈ classicalCWSkeleton X n := by
  apply Set.mem_iUnion.1
  rw [CWComplex.iUnion_skeletonLT_eq_complex]
  exact Set.mem_univ x

noncomputable section

/-- The actual CW skeleton inclusions form a colimit cocone in topological spaces. -/
def classicalCWSkeletonIsColimit : IsColimit (classicalCWSkeletonCocone X) := by
  let c := classicalCWSkeletonCocone X
  -- The underlying union of the increasing skeleta is a colimit of sets.
  let D := classicalCWSkeletonDiagram X ⋙ forget TopCat
  let d : Cocone D := (forget TopCat).mapCocone c
  have hType : IsColimit d := by
    refine Classical.choice ((Types.isColimit_iff_coconeTypesIsColimit d).2 ?_)
    constructor
    constructor
    · intro x y hxy
      obtain ⟨m, a, rfl⟩ := D.ιColimitType_jointly_surjective x
      obtain ⟨n, b, rfl⟩ := D.ιColimitType_jointly_surjective y
      simp only [Functor.descColimitType_ιColimitType_apply] at hxy
      change (a : classicalCWSkeleton X m).val = (b : classicalCWSkeleton X n).val at hxy
      refine D.ιColimitType_eq_of_map_eq_map a b (k := max m n)
        (homOfLE (le_max_left m n)) (homOfLE (le_max_right m n)) ?_
      change Set.inclusion (classicalCWSkeleton_mono X (le_max_left m n)) a =
        Set.inclusion (classicalCWSkeleton_mono X (le_max_right m n)) b
      exact Subtype.ext hxy
    · apply (Functor.CoconeTypes.descColimitType_surjective_iff _).2
      intro x
      obtain ⟨n, hn⟩ := exists_mem_skeleton X x
      exact ⟨n, ⟨x, hn⟩, rfl⟩
  -- The CW weak topology is precisely the final topology of these inclusions.
  refine Classical.choice ((TopCat.nonempty_isColimit_iff_eq_coinduced c hType).2 ?_)
  apply TopologicalSpace.ext_isClosed
  intro A
  rw [isClosed_iSup_iff]
  simp only [isClosed_coinduced]
  change IsClosed A ↔ ∀ n, IsClosed ((Subtype.val : classicalCWSkeleton X n → X) ⁻¹' A)
  exact classicalCW_isClosed_iff_skeleton X A

end
end HigherToposTheory
