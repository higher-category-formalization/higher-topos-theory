module
public import HigherToposTheory.Chapter7.GradedFrontier
public import Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-! The finite-support strata are the relative interiors of faces of Mathlib's
actual standard topological simplex. Closure of a realized stratum is its closed
face, constructed here on the original simplex via a moving convex combination. -/
@[expose] public section
open Set Topology Convexity
namespace HigherToposTheory.SimplexFrontier
open HigherToposTheory.GradedFrontier
variable {I : Type*}

def openFace (S : Finset I) : Set (StdSimplex ℝ I) := {y | y.weights.support = S}
def closedFace (S : Finset I) : Set (StdSimplex ℝ I) := {y | y.weights.support ⊆ S}

theorem closedFace_isClosed (S : Finset I) : IsClosed (closedFace S) := by
  classical
  have h : closedFace S = ⋂ i ∈ (S : Set I)ᶜ, {y : StdSimplex ℝ I | y.weights i = 0} := by
    ext y
    simp only [closedFace,mem_ofPred_eq,mem_iInter,mem_compl_iff,Finset.mem_coe]
    constructor
    · intro h i hi
      by_contra hn
      exact hi (h (Finsupp.mem_support_iff.mpr hn))
    · intro h i hi
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hi) (h i hn)
  rw [h]; exact isClosed_biInter fun i _ ↦ isClosed_eq (StdSimplex.continuous_weights_apply ℝ i) continuous_const

theorem closure_openFace_subset (S : Finset I) :
    closure (openFace S) ⊆ closedFace S :=
  closure_minimal (fun y hy ↦ (show y.weights.support = S from hy).le) (closedFace_isClosed S)

noncomputable def segment (x y : StdSimplex ℝ I) (t : unitInterval) : StdSimplex ℝ I :=
  convexCombPair (R:=ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) x y

theorem segment_support (x y : StdSimplex ℝ I) (h : x.weights.support ⊆ y.weights.support)
    (t : unitInterval) (ht : 0 < t) : (segment x y t).weights.support = y.weights.support := by
  classical
  have ht' : 0 < (t : ℝ) := ht
  have hn : 0 ≤ ((unitInterval.symm t : unitInterval) : ℝ) := (unitInterval.symm t).property.1
  ext i
  simp only [Finsupp.mem_support_iff,segment,StdSimplex.weights_convexCombPair,Finsupp.coe_add,
    Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro hw eq
    have hx : x.weights i = 0 := by
      by_contra nx
      exact (Finsupp.mem_support_iff.mp (h (Finsupp.mem_support_iff.mpr nx))) eq
    exact hw (by simp [eq,hx])
  · intro hy
    have hypos := lt_of_le_of_ne (y.nonneg i) (Ne.symm hy)
    exact ne_of_gt (add_pos_of_nonneg_of_pos (mul_nonneg hn (x.nonneg i)) (mul_pos ht' hypos))

/-- There may be no points of empty support, hence the realization witness y.
No local-closedness or triangulation theorem is assumed. -/
theorem closure_openFace (y : StdSimplex ℝ I) :
    closure (openFace y.weights.support) = closedFace y.weights.support := by
  refine Subset.antisymm (closure_openFace_subset _) ?_
  intro x hx
  have h0 : (0 : unitInterval) ∈ closure (Ioi 0) := by
    rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from ⟨1,zero_lt_one⟩)]
    exact le_rfl
  have m : MapsTo (segment x y) (Ioi 0) (openFace y.weights.support) :=
    fun t ht ↦ segment_support x y hx t ht
  have z := map_mem_closure (StdSimplex.continuous_convexCombPair x y) h0 m
  simpa [segment] using z

noncomputable def faceStrata : Stratification (StdSimplex ℝ I) (Finset I) where
  tag x := x.weights.support
  weight S := S.card - 1
  lower {x S} hx hne := by
    have hle := closure_openFace_subset S hx
    have hlt : x.weights.support.card < S.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hle,hne⟩)
    have hp := Finset.card_pos.mpr x.support_weights_nonempty
    omega

/-- Original relative boundary for arbitrary face unions and arbitrary subsets K,
including nonclosed K, in the actual topological simplex. -/
theorem faceRank_relative_drop [Fintype I] (K : Set (StdSimplex ℝ I)) (C : Set (Finset I))
    (hn : faceStrata.rank K ≠ 0) : faceStrata.rank (trace K (faceStrata.tag ⁻¹' C)) < faceStrata.rank K :=
  faceStrata.relative_drop K C hn

theorem faceRank_le [Fintype I] (K : Set (StdSimplex ℝ I)) :
    faceStrata.rank K ≤ Fintype.card I := by
  apply (faceStrata.rank_le_iff _ _).mpr
  intro x _
  change x.weights.support.card - 1 < Fintype.card I
  have hle := Finset.card_le_univ x.weights.support
  have hp := Finset.card_pos.mpr x.support_weights_nonempty
  omega

/-- The barycentric point has strictly positive weight at every vertex. -/
noncomputable def uniformPoint [Fintype I] [Nonempty I] : StdSimplex ℝ I where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (Fintype.card I : ℝ)⁻¹)
  nonneg i := by simp
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp [nsmul_eq_mul, Fintype.card_ne_zero]

/-- This is a sharp bound on the whole simplex, not merely a conventional
choice of weights on its faces. Both sides vanish for the empty simplex. -/
theorem faceRank_univ [Fintype I] :
    faceStrata.rank (Set.univ : Set (StdSimplex ℝ I)) = Fintype.card I := by
  apply Nat.le_antisymm (faceRank_le _)
  by_cases h : Nonempty I
  · let _ := h
    have hs : (uniformPoint (I := I)).weights.support = Finset.univ := by
      ext i; simp [uniformPoint,Fintype.card_ne_zero]
    have ht := (faceStrata.rank_le_iff _ _).mp (Nat.le_refl _) (uniformPoint (I := I)) (Set.mem_univ _)
    change (uniformPoint (I := I)).weights.support.card - 1 < _ at ht
    rw [hs,Finset.card_univ] at ht
    omega
  · let _ := not_nonempty_iff.mp h
    simp
end HigherToposTheory.SimplexFrontier
