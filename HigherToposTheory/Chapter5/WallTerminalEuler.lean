module

public import HigherToposTheory.Chapter5.ReducedProjectiveClassGroup
public import HigherToposTheory.Chapter5.WallChainTruncation
public import HigherToposTheory.Chapter5.WallLowerCycles

/-!
# The terminal homology class in Wall's finiteness argument

For the bounded projective chain model used in the terminal stage of Wall's
argument (HTT Remark 5.4.1.6), exactness below the top degree makes the good
lower truncation quasi-isomorphic to the original complex. Its only surviving
term is the top homology module, which represents the signed Euler class.
-/

public section

open CategoryTheory Limits HomologicalComplex

namespace HigherToposTheory

universe u v

/-- The top homology of a finite projective chain model exact below the top
degree is finite projective. -/
theorem finite_projective_homology_of_exactAt_below_of_isZero_above {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{v} R) ℕ) (m : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (hExact : ∀ i < m, C.ExactAt i) (hAbove : ∀ i > m, IsZero (C.X i)) :
    Module.Finite R (C.homology m) ∧ Module.Projective R (C.homology m) := by
  have ⟨hFinite, hProjective⟩ :=
    finite_projective_cycles_of_exactAt_below C m
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hExact
  have hIncoming : C.d (m + 1) m = 0 := (hAbove _ (Nat.lt_succ_self m)).eq_of_src _ _
  let e := ((wallLowerTruncationXIsoCycles C m).symm ≪≫
    wallLowerTruncationTopIsoHomology C m hIncoming).toLinearEquiv
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

/-- For a finite projective complex supported at or below `m` and exact
below `m`, its reduced Wall Euler class is the signed class of its top
homology. The comparison uses the actual good truncation inclusion. -/
theorem wallEulerChar_eq_signed_homology {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (m : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (hExact : ∀ i < m, C.ExactAt i) (hAbove : ∀ i > m, IsZero (C.X i)) :
    letI := (finite_projective_homology_of_exactAt_below_of_isZero_above C m hExact hAbove).1
    letI := (finite_projective_homology_of_exactAt_below_of_isZero_above C m hExact hAbove).2
    wallEulerChar C (m + 1) = (-1 : ℤ) ^ m • ReducedK0.ofModule R (C.homology m) := by
  let T := wallLowerTruncation C m
  have ⟨hFinite, hProjective⟩ :=
    finite_projective_cycles_of_exactAt_below C m
      (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) hExact
  have : ∀ i, Module.Finite R (T.X i) :=
    fun i ↦ finite_wallLowerTruncation_X C m i (fun _ _ ↦ inferInstance)
  have : ∀ i, Module.Projective R (T.X i) :=
    fun i ↦ projective_wallLowerTruncation_X C m i (fun _ _ ↦ inferInstance)
  have : QuasiIso (wallLowerTruncationι C m) :=
    (quasiIso_wallLowerTruncationι_iff C m).2 hExact
  have hχ : wallEulerChar T (m + 1) = wallEulerChar C (m + 1) :=
    wallEulerChar_eq_of_quasiIso (wallLowerTruncationι C m) (m + 1)
      (fun i hi ↦ ModuleCat.subsingleton_of_isZero
        (isZero_wallLowerTruncation_X_above C le_rfl hAbove hi))
      (fun i hi ↦ ModuleCat.subsingleton_of_isZero (hAbove i hi))
  have hLow : wallEulerChar T m = 0 :=
    wallEulerChar_eq_zero_of_free_below T m fun i hi ↦ by
      have := ModuleCat.subsingleton_of_isZero (isZero_wallLowerTruncation_X C hi)
      infer_instance
  have hIncoming : C.d (m + 1) m = 0 := (hAbove _ (Nat.lt_succ_self m)).eq_of_src _ _
  have hTop := finite_projective_homology_of_exactAt_below_of_isZero_above C m hExact hAbove
  have := hTop.1
  have := hTop.2
  rw [← hχ, wallEulerChar_succ, hLow, zero_add,
    ReducedK0.ofModule_congr (wallLowerTruncationTopIsoHomology C m hIncoming).toLinearEquiv]

/-- Under the terminal support and exactness hypotheses, vanishing of the
reduced Wall Euler class detects stable freeness of the top homology. -/
theorem wallEulerChar_eq_zero_iff_stablyFree_homology {R : Type u} [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (m : ℕ)
    [∀ i, Module.Finite R (C.X i)] [∀ i, Module.Projective R (C.X i)]
    (hExact : ∀ i < m, C.ExactAt i) (hAbove : ∀ i > m, IsZero (C.X i)) :
    wallEulerChar C (m + 1) = 0 ↔ Module.IsStablyFree R (C.homology m) := by
  have ⟨hFinite, hProjective⟩ :=
    finite_projective_homology_of_exactAt_below_of_isZero_above C m hExact hAbove
  rw [← ReducedK0.ofModule_eq_zero_iff (C.homology m),
    wallEulerChar_eq_signed_homology C m hExact hAbove]
  rcases neg_one_pow_eq_or ℤ m with h | h <;> simp [h]

end HigherToposTheory
