module

import HigherToposTheory.Chapter1.DiscreteTopologicalCategory
import HigherToposTheory.Chapter1.TopologicalEquivalences
import HigherToposTheory.Chapter5.FilteredTopologicalCategoryComparison
import HigherToposTheory.Chapter5.FilteredTopologicalInvariance
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.Topology.CWComplex.Classical.Finite

/-!
# Examples: CW-complex test and weak-equivalence invariance of filtered topological categories

Exercises the exported theorems of `FilteredTopologicalInvariance` for
[HTT Remarks 5.3.1.4 and 5.3.1.5, printed p. 382](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=400):

1. **Non-identity, non-discrete weak equivalence (Remark 5.3.1.5)**: the projection functor
   `intervalToTerminal : unitIntervalMonoid → discreteTopologicalCategory (Discrete PUnit)`
   collapses the contractible mapping space `[0, 1]` to a point. It is a genuine weak equivalence
   between non-isomorphic topological categories (`unitIntervalMonoid` has non-invertible arrows),
   and `isFiltered_iff_of_isGeometricEquivalence` transfers filteredness from the discrete terminal
   category to `unitIntervalMonoid` (and `isFiltered_iff_of_areEquivalent` transfers along chains).
2. **Negative control for Remark 5.3.1.5**: `discreteTopologicalCategory (Discrete (ULift Bool))`
   is not filtered (two distinct objects with no common target), so `isFiltered_iff_of_areEquivalent`
   proves `¬ AreEquivalent unitIntervalMonoid discreteBool`.
3. **Non-constant map from a non-sphere finite CW complex (Remark 5.3.1.4)**: equipping the unit
   interval `I = [0, 1]` with its standard 3-cell classical CW complex structure (two `0`-cells at
   `0, 1` and one `1`-cell on `(0, 1)`), `IsFiltered.nullhomotopic_of_finiteCW` applies to the
   non-constant inclusion `t ↦ ULift.up t` into the mapping space of `unitIntervalMonoid`.
4. **Negative control separating `(2')` / nonempty `(2'')` from full `(2'')` without `(1')`
   (Remark 5.3.1.4)**: `discreteBool` satisfies `SatisfiesSphereTest` (and hence
   `SatisfiesNonemptyFiniteCWTest` by `sphereTest_iff_nonemptyFiniteCWTest`), yet fails
   `SatisfiesFiniteCWTest` on the empty finite CW complex `PEmpty` and fails `IsFiltered`.
-/

open CategoryTheory EnrichedCategory HigherToposTheory HigherToposTheory.TopologicalCategory
open Metric Set Topology
open scoped unitInterval

namespace HigherToposTheory.FilteredTopologicalInvarianceExamples

universe u v w

noncomputable section

/-- The terminal discrete topological category with one object and singleton mapping space. -/
private abbrev discreteTerminal : TopologicalCategory.{u, u} :=
  discreteTopologicalCategory (Discrete PUnit.{u + 1})

/-- The discrete topological category on two objects `false, true` with only identity morphisms. -/
private abbrev discreteBool : TopologicalCategory.{u, u} :=
  discreteTopologicalCategory (Discrete (ULift.{u} Bool))

/-- The non-identity topological functor collapsing the multiplicative monoid `[0, 1]` to the
terminal discrete category. -/
private def intervalToTerminal :
    EnrichedFunctor CompactlyGeneratedWeakHausdorff.{u}
      unitIntervalMonoid.{u, v} discreteTerminal.{u} where
  obj _ := Discrete.mk PUnit.unit
  map _ _ := cgHom (ContinuousMap.const _ (𝟙 (Discrete.mk PUnit.unit)))
  map_id _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl
  map_comp _ _ _ := by
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro _
    rfl

private theorem interval_to_terminal_weakEquiv :
    IsWeakHomotopyEquivalence
      (cgContinuousMap (intervalToTerminal.{u, v}.map PUnit.unit PUnit.unit)) := by
  let f : C(homSpace (C := unitIntervalMonoid.{u, v}) PUnit.unit PUnit.unit,
      homSpace (C := discreteTerminal.{u}) (Discrete.mk PUnit.unit) (Discrete.mk PUnit.unit)) :=
    cgContinuousMap (intervalToTerminal.{u, v}.map PUnit.unit PUnit.unit)
  let g : C(homSpace (C := discreteTerminal.{u}) (Discrete.mk PUnit.unit) (Discrete.mk PUnit.unit),
      homSpace (C := unitIntervalMonoid.{u, v}) PUnit.unit PUnit.unit) :=
    ContinuousMap.const _ (ULift.up (1 : I))
  have hL : (g.comp f).Homotopy (ContinuousMap.id _) :=
    { toFun := fun p ↦ ULift.up (Set.Icc.convexComb 1 p.2.down p.1)
      continuous_toFun := continuous_uliftUp.comp (Set.Icc.continuous_convexComb_prod.comp
        (continuous_const.prodMk ((continuous_uliftDown.comp continuous_snd).prodMk continuous_fst)))
      map_zero_left := fun _ ↦ congrArg ULift.up (Set.Icc.convexComb_zero _ _)
      map_one_left := fun _ ↦ congrArg ULift.up (Set.Icc.convexComb_one _ _) }
  have hR : (f.comp g).Homotopy (ContinuousMap.id _) :=
    ContinuousMap.Homotopy.refl _
  exact isWeakHomotopyEquivalence_of_homotopyInverse f g hL hR

/-- `intervalToTerminal` is a genuine weak equivalence of topological categories. -/
private theorem intervalToTerminal_isGeometricEquivalence :
    IsGeometricEquivalence intervalToTerminal.{u, v} := by
  rw [isGeometricEquivalence_iff_weakHomotopyEquivalence]
  refine ⟨fun _ _ ↦ interval_to_terminal_weakEquiv.{u, v}, fun d ↦ ?_⟩
  cases d with | mk x =>
    cases x
    exact ⟨PUnit.unit, ⟨Iso.refl _⟩⟩

private theorem discreteTerminal_isFiltered : discreteTerminal.{u}.IsFiltered := by
  rw [isFiltered_discreteTopologicalCategory_iff]
  exact {
    cocone_objs := fun x y ↦ ⟨Discrete.mk PUnit.unit,
      Discrete.eqToHom (by cases x; rfl), Discrete.eqToHom (by cases y; rfl), trivial⟩
    cocone_maps := fun {x y} f g ↦ ⟨y, 𝟙 y, Subsingleton.elim _ _⟩
    nonempty := ⟨Discrete.mk PUnit.unit⟩ }

/-- **HTT Remark 5.3.1.5 positive witness**: transferring filteredness across the non-identity
weak equivalence `intervalToTerminal` shows that the non-discrete topological category
`unitIntervalMonoid` is filtered (even with independent object universe `v` vs `u`). -/
example : unitIntervalMonoid.{u, v}.IsFiltered :=
  (isFiltered_iff_of_isGeometricEquivalence intervalToTerminal.{u, v}
    intervalToTerminal_isGeometricEquivalence.{u, v}).2 discreteTerminal_isFiltered.{u}

private theorem unitIntervalMonoid_isFiltered : unitIntervalMonoid.{u, v}.IsFiltered :=
  (isFiltered_iff_of_isGeometricEquivalence intervalToTerminal.{u, v}
    intervalToTerminal_isGeometricEquivalence.{u, v}).2 discreteTerminal_isFiltered.{u}

/-- Transferring filteredness along `AreEquivalent` directly. -/
private theorem unitIntervalMonoid_areEquivalent_discreteTerminal :
    AreEquivalent unitIntervalMonoid.{u, u} discreteTerminal.{u} :=
  Relation.EqvGen.rel _ _ ⟨intervalToTerminal.{u, u}, intervalToTerminal_isGeometricEquivalence.{u, u}⟩

example : unitIntervalMonoid.{u, u}.IsFiltered :=
  (isFiltered_iff_of_areEquivalent unitIntervalMonoid_areEquivalent_discreteTerminal.{u}).2
    discreteTerminal_isFiltered.{u}

/-- **Negative control (HTT Remark 5.3.1.5)**: `discreteBool` is not filtered. -/
private theorem discreteBool_not_isFiltered : ¬ discreteBool.{u}.IsFiltered := by
  intro h
  obtain ⟨z, hz⟩ := h.1 2 ![Discrete.mk (ULift.up false), Discrete.mk (ULift.up true)]
  obtain ⟨f0⟩ := hz 0
  obtain ⟨f1⟩ := hz 1
  let z' : Discrete (ULift.{u} Bool) := z
  have h0 : ULift.up false = z'.as :=
    Discrete.eq_of_hom (X := Discrete.mk (ULift.up false)) (Y := z') f0
  have h1 : ULift.up true = z'.as :=
    Discrete.eq_of_hom (X := Discrete.mk (ULift.up true)) (Y := z') f1
  have hEq : (false : Bool) = true := congrArg ULift.down (h0.trans h1.symm)
  cases hEq

/-- By `isFiltered_iff_of_areEquivalent`, `unitIntervalMonoid` and `discreteBool` are not
equivalent. -/
example : ¬ AreEquivalent unitIntervalMonoid.{u, u} discreteBool.{u} := fun hEq ↦
  discreteBool_not_isFiltered.{u}
    ((isFiltered_iff_of_areEquivalent hEq).1 unitIntervalMonoid_isFiltered.{u, u})

/-! ### Standard 3-cell finite classical CW structure on the unit interval `I = [0, 1]` -/

private def intervalCell : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | _ + 2 => Empty

private theorem fin1_norm_eq (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (abs_nonneg (x 0))).2 fun i ↦ by
      rw [Subsingleton.elim i 0, Real.norm_eq_abs]
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x 0

private def intervalEdgeMap : PartialEquiv (Fin 1 → ℝ) I where
  toFun x := Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2)
  invFun t := fun _ ↦ 2 * (t : ℝ) - 1
  source := ball (0 : Fin 1 → ℝ) 1
  target := {t : I | (0 : ℝ) < t ∧ (t : ℝ) < 1}
  map_source' x hx := by
    have hnorm : |x 0| < 1 := by
      rw [mem_ball_zero_iff, fin1_norm_eq] at hx
      exact hx
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hnorm
    have hmem : (x 0 + 1) / 2 ∈ I := ⟨by linarith, by linarith⟩
    change (0 : ℝ) < (Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2) : ℝ) ∧
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2) : ℝ) < 1
    rw [Set.projIcc_of_mem zero_le_one hmem]
    constructor <;> linarith
  map_target' t ht := by
    rw [mem_ball_zero_iff, fin1_norm_eq, abs_lt]
    have hlo : (0 : ℝ) < t := ht.1
    have hhi : (t : ℝ) < 1 := ht.2
    constructor <;> linarith
  left_inv' x hx := by
    have hnorm : |x 0| < 1 := by
      rw [mem_ball_zero_iff, fin1_norm_eq] at hx
      exact hx
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hnorm
    have hmem : (x 0 + 1) / 2 ∈ I := ⟨by linarith, by linarith⟩
    ext i
    rw [Subsingleton.elim i 0]
    change 2 * (Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2) : ℝ) - 1 = x 0
    rw [Set.projIcc_of_mem zero_le_one hmem]
    ring
  right_inv' t _ := by
    apply Subtype.ext
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * (t : ℝ) - 1) + 1) / 2) : ℝ) = t
    rw [show ((2 * (t : ℝ) - 1) + 1) / 2 = (t : ℝ) by ring,
      Set.projIcc_of_mem zero_le_one t.property]

private def intervalVertexMap (b : Bool) : PartialEquiv (Fin 0 → ℝ) I where
  toFun _ := if b then 1 else 0
  invFun _ := 0
  source := ball (0 : Fin 0 → ℝ) 1
  target := {if b then (1 : I) else 0}
  map_source' _ _ := Set.mem_singleton _
  map_target' _ _ := mem_ball_self zero_lt_one
  left_inv' x _ := Subsingleton.elim _ x
  right_inv' _ ht := (Set.mem_singleton_iff.1 ht).symm

private def intervalMap : (n : ℕ) → intervalCell n → PartialEquiv (Fin n → ℝ) I
  | 0, b => intervalVertexMap b
  | 1, () => intervalEdgeMap
  | _ + 2, e => e.elim

private theorem intervalEdge_image_closedBall :
    (intervalEdgeMap '' closedBall (0 : Fin 1 → ℝ) 1) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro t
  refine ⟨fun _ ↦ 2 * (t : ℝ) - 1, ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, fin1_norm_eq, abs_le]
    constructor <;> linarith [unitInterval.nonneg t, unitInterval.le_one t]
  · apply Subtype.ext
    change (Set.projIcc (0 : ℝ) 1 zero_le_one (((2 * (t : ℝ) - 1) + 1) / 2) : ℝ) = t
    rw [show ((2 * (t : ℝ) - 1) + 1) / 2 = (t : ℝ) by ring,
      Set.projIcc_of_mem zero_le_one t.property]

@[instance_reducible]
private def intervalCWComplex : CWComplex (Set.univ : Set I) where
  cell := intervalCell
  map := intervalMap
  source_eq n i := by
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n => exact i.elim
  continuousOn n i := by
    cases n with
    | zero => exact continuous_const.continuousOn
    | succ n =>
      cases n with
      | zero =>
        exact ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).comp
          (((continuous_apply (0 : Fin 1)).add continuous_const).div_const 2)).continuousOn
      | succ n => exact i.elim
  continuousOn_symm n i := by
    cases n with
    | zero => exact continuous_const.continuousOn
    | succ n =>
      cases n with
      | zero =>
        exact (continuous_pi fun _ ↦
          (continuous_const.mul continuous_subtype_val).sub continuous_const).continuousOn
      | succ n => exact i.elim
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    cases n with
    | zero =>
      cases m with
      | zero =>
        have hij : i ≠ j := fun h ↦ hne (congrArg (Sigma.mk 0) h)
        refine Set.disjoint_left.2 ?_
        rintro _ ⟨_, _, rfl⟩ ⟨_, _, hEq⟩
        cases i <;> cases j
        · exact hij rfl
        · exact zero_ne_one (congrArg Subtype.val hEq.symm)
        · exact zero_ne_one (congrArg Subtype.val hEq)
        · exact hij rfl
      | succ m =>
        cases m with
        | zero =>
          cases j
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨_, _, rfl⟩ ⟨y, hy, hEq⟩
          have hmem : intervalEdgeMap y ∈ intervalEdgeMap.target := intervalEdgeMap.map_source hy
          change (0 : ℝ) < (intervalEdgeMap y : ℝ) ∧ (intervalEdgeMap y : ℝ) < 1 at hmem
          cases i
          · have hEq' : (intervalEdgeMap y : ℝ) = 0 := congrArg Subtype.val hEq
            linarith [hmem.1]
          · have hEq' : (intervalEdgeMap y : ℝ) = 1 := congrArg Subtype.val hEq
            linarith [hmem.2]
        | succ m => exact j.elim
    | succ n =>
      cases n with
      | zero =>
        cases i
        cases m with
        | zero =>
          refine Set.disjoint_left.2 ?_
          rintro _ ⟨x, hx, rfl⟩ ⟨_, _, hEq⟩
          have hmem : intervalEdgeMap x ∈ intervalEdgeMap.target := intervalEdgeMap.map_source hx
          change (0 : ℝ) < (intervalEdgeMap x : ℝ) ∧ (intervalEdgeMap x : ℝ) < 1 at hmem
          cases j
          · have hEq' : (intervalEdgeMap x : ℝ) = 0 := congrArg Subtype.val hEq.symm
            linarith [hmem.1]
          · have hEq' : (intervalEdgeMap x : ℝ) = 1 := congrArg Subtype.val hEq.symm
            linarith [hmem.2]
        | succ m =>
          cases m with
          | zero =>
            cases j
            exact (hne rfl).elim
          | succ m => exact j.elim
      | succ n => exact i.elim
  mapsTo' n i := by
    cases n with
    | zero =>
      refine ⟨fun _ ↦ ∅, ?_⟩
      rw [sphere_eq_empty_of_subsingleton one_ne_zero]
      exact mapsTo_empty _ _
    | succ n =>
      cases n with
      | zero =>
        refine ⟨fun m ↦ match m with
          | 0 => (Finset.univ : Finset Bool)
          | _ + 1 => ∅, fun x hx ↦ ?_⟩
        have hnorm : |x 0| = 1 := by
          rw [mem_sphere_zero_iff_norm, fin1_norm_eq] at hx
          exact hx
        refine mem_iUnion₂.2 ⟨0, Nat.zero_lt_one, ?_⟩
        rcases eq_or_eq_neg_of_abs_eq hnorm with h1 | hneg1
        · refine mem_iUnion₂.2 ⟨(true : Bool), Finset.mem_univ (α := Bool) true,
            ⟨0, mem_closedBall_self zero_le_one, ?_⟩⟩
          apply Subtype.ext
          change (1 : ℝ) = (Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2) : ℝ)
          rw [h1, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
            Set.projIcc_of_mem zero_le_one unitInterval.one_mem]
        · refine mem_iUnion₂.2 ⟨(false : Bool), Finset.mem_univ (α := Bool) false,
            ⟨0, mem_closedBall_self zero_le_one, ?_⟩⟩
          apply Subtype.ext
          change (0 : ℝ) = (Set.projIcc (0 : ℝ) 1 zero_le_one ((x 0 + 1) / 2) : ℝ)
          rw [hneg1, show ((-1 : ℝ) + 1) / 2 = 0 by norm_num,
            Set.projIcc_of_mem zero_le_one unitInterval.zero_mem]
      | succ n => exact i.elim
  closed' A _ hA := by
    have h1 := hA 1 ()
    change IsClosed (A ∩ (intervalEdgeMap '' closedBall (0 : Fin 1 → ℝ) 1)) at h1
    rwa [intervalEdge_image_closedBall, Set.inter_univ] at h1
  union' := by
    apply Set.eq_univ_of_forall
    intro t
    refine mem_iUnion₂.2 ⟨1, (), ?_⟩
    change t ∈ intervalEdgeMap '' closedBall (0 : Fin 1 → ℝ) 1
    rw [intervalEdge_image_closedBall]
    exact Set.mem_univ t

private theorem intervalCWComplex_finite :
    let _ := intervalCWComplex
    CWComplex.Finite (Set.univ : Set I) := by
  let _ := intervalCWComplex
  refine CWComplex.finite_of_finite_cells ?_
  let f : Bool ⊕ Unit → (Σ n, intervalCell n) :=
    Sum.elim (fun b ↦ ⟨0, b⟩) (fun u ↦ ⟨1, u⟩)
  have hf : Function.Surjective f := by
    rintro ⟨n, i⟩
    cases n with
    | zero => exact ⟨Sum.inl i, rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨Sum.inr i, rfl⟩
      | succ n => exact i.elim
  exact Finite.of_surjective f hf

/-- **HTT Remark 5.3.1.4 positive witness**: applying `IsFiltered.nullhomotopic_of_finiteCW` to the
non-constant identity map `t ↦ ULift.up t` from the 3-cell finite classical CW complex `I = [0, 1]`
into the mapping space of the non-discrete filtered topological category `unitIntervalMonoid`. -/
example :
    let a : C(I, homSpace (C := unitIntervalMonoid.{u, v}) PUnit.unit PUnit.unit) :=
      ⟨ULift.up, continuous_uliftUp⟩
    a 0 ≠ a 1 ∧
    ∃ (z : unitIntervalMonoid.{u, v}) (g : homSpace PUnit.unit z) (b : homSpace PUnit.unit z),
      ((postcomposeHomSpace PUnit.unit g).comp a).Homotopic (ContinuousMap.const _ b) := by
  let _ : CWComplex (Set.univ : Set I) := intervalCWComplex
  have : CWComplex.Finite (Set.univ : Set I) := intervalCWComplex_finite
  let a : C(I, homSpace (C := unitIntervalMonoid.{u, v}) PUnit.unit PUnit.unit) :=
    ⟨ULift.up, continuous_uliftUp⟩
  refine ⟨fun h ↦ zero_ne_one (congrArg (fun p : ULift.{u} I ↦ (p.down : ℝ)) h),
    unitIntervalMonoid_isFiltered.{u, v}.nullhomotopic_of_finiteCW PUnit.unit PUnit.unit I a⟩

/-- **Negative control (HTT Remark 5.3.1.4)**: `discreteBool` satisfies clause `(2')` (and hence
`SatisfiesNonemptyFiniteCWTest` via `sphereTest_iff_nonemptyFiniteCWTest`) because every nonempty
space mapping into a hom space forces source and target to coincide, where the hom space is a
singleton. -/
private theorem discreteBool_satisfiesSphereTest : discreteBool.{u}.SatisfiesSphereTest := by
  intro x y n a
  let x' : Discrete (ULift.{u} Bool) := x
  let y' : Discrete (ULift.{u} Bool) := y
  let s₀ : unitSphere n := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hxy : x' = y' := Discrete.ext (Discrete.eq_of_hom (X := x') (Y := y') (a s₀))
  have hxy' : x = y := hxy
  subst hxy'
  let idX : homSpace (C := discreteBool.{u}) x x := 𝟙 x'
  refine ⟨x, idX, idX, ?_⟩
  have hConst : (postcomposeHomSpace (C := discreteBool.{u}) x idX).comp a =
      ContinuousMap.const _ idX := by
    ext s
    exact Subsingleton.elim (α := x' ⟶ x') _ _
  rw [hConst]

example : discreteBool.{u}.SatisfiesNonemptyFiniteCWTest.{u, u, w} :=
  (sphereTest_iff_nonemptyFiniteCWTest.{u, u, w} discreteBool.{u}).1
    discreteBool_satisfiesSphereTest.{u}

@[instance_reducible]
private def emptyCWComplex : CWComplex (Set.univ : Set PEmpty.{w + 1}) where
  cell _ := PEmpty.{w + 1}
  map _ i := i.elim
  source_eq _ i := i.elim
  continuousOn _ i := i.elim
  continuousOn_symm _ i := i.elim
  pairwiseDisjoint' := fun ⟨_, i⟩ _ ↦ i.elim
  mapsTo' _ i := i.elim
  closed' _ _ _ := isClosed_discrete _
  union' := Set.eq_univ_of_forall fun x ↦ x.elim

/-- Yet `discreteBool` fails `SatisfiesFiniteCWTest` on the empty finite CW complex `PEmpty`,
showing why clause `(1')` is necessary for the empty complex in `isFiltered_iff_finiteCWTest`. -/
example : ¬ discreteBool.{u}.SatisfiesFiniteCWTest.{u, u, w} := by
  intro hCW
  let _ : CWComplex (Set.univ : Set PEmpty.{w + 1}) := emptyCWComplex.{w}
  have : CWComplex.Finite (Set.univ : Set PEmpty.{w + 1}) :=
    CWComplex.finite_of_finite_cells (Finite.of_subsingleton (α := Σ _ : ℕ, PEmpty.{w + 1}))
  let emptyMap : C(PEmpty.{w + 1},
      homSpace (C := discreteBool.{u})
        (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up true))) :=
    ⟨fun x ↦ x.elim, continuous_of_discreteTopology⟩
  obtain ⟨z, g, b, _⟩ :=
    hCW (Discrete.mk (ULift.up false)) (Discrete.mk (ULift.up true)) PEmpty.{w + 1} emptyMap
  let z' : Discrete (ULift.{u} Bool) := z
  have h0 : ULift.up false = z'.as :=
    Discrete.eq_of_hom (X := Discrete.mk (ULift.up false)) (Y := z') b
  have h1 : ULift.up true = z'.as :=
    Discrete.eq_of_hom (X := Discrete.mk (ULift.up true)) (Y := z') g
  have hEq : (false : Bool) = true := congrArg ULift.down (h0.trans h1.symm)
  cases hEq

end

end HigherToposTheory.FilteredTopologicalInvarianceExamples
