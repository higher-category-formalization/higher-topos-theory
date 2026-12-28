module

public import HigherToposTheory.Chapter7.WielandOperationTest
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Transport of square operations

For the tensor extension argument related to HTT Warning 7.2.2.31, operations
in the word span must commute with maps such as the positive tensor inclusion.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem word_natural {n D : ℕ} (w : List ℕ) {M N : UnstableModule}
    (f : M.Hom N) (x : M.grade n) :
    word n D w N (f.map n x) = f.map D (word n D w M x) := by
  by_cases h : n + w.sum = D
  · subst D
    induction w with
    | nil => rw [List.sum_nil, Nat.add_zero, word_nil, word_nil]
    | cons k w ih =>
      rw [List.sum_cons, Nat.add_comm k, ← Nat.add_assoc, word_cons, word_cons, ih, f.comm_sq]
  · rw [word_eq_zero_of_ne h]
    exact (map_zero (f.map D)).symm

/-- Every linear combination of words commutes with morphisms of unstable modules. -/
public theorem opSpan_natural {n D : ℕ} (T : OpSpan n D) {M N : UnstableModule}
    (f : M.Hom N) (x : M.grade n) :
    T.val N (f.map n x) = f.map D (T.val M x) := by
  obtain ⟨T, hT⟩ := T
  change T N (f.map n x) = f.map D (T M x)
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨w, rfl⟩ := h
    exact word_natural w f x
  | zero => exact (map_zero (f.map D)).symm
  | add T U _ _ ht hu =>
    exact (congrArg₂ (· + ·) ht hu).trans (map_add (f.map D) _ _).symm
  | smul a T _ ht =>
    exact (congrArg (a • ·) ht).trans (map_smul (f.map D) _ _).symm

/-- Precompose an operation with the square of index `k` in degree `n`. -/
@[expose] public noncomputable def preSq (n k D : ℕ) :
    OpSpan (n + k) D →ₗ[ZMod 2] OpSpan n D := by
  let L : Operations (n + k) D →ₗ[ZMod 2] Operations n D :=
    { toFun := fun T M => (T M).comp (M.sq k n)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply L.restrict
  change Submodule.span (ZMod 2) (Set.range (word (n + k) D)) ≤
    (Submodule.span (ZMod 2) (Set.range (word n D))).comap L
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  apply Submodule.subset_span (R := ZMod 2) (s := Set.range (word n D))
  exact ⟨w ++ [k], funext fun M => LinearMap.ext fun x => word_append_singleton n D w k M x⟩

/-- Evaluation of the precomposed operation on an unstable module. -/
public theorem preSq_apply (n k D : ℕ) (T : OpSpan (n + k) D)
    (M : UnstableModule) (x : M.grade n) :
    (preSq n k D T).val M x = T.val M (M.sq k n x) := rfl

/-- On a word, precomposition appends the innermost square on the right. -/
public theorem preSq_word (n k D : ℕ) (w : List ℕ) :
    (preSq n k D ⟨word (n + k) D w, Submodule.subset_span ⟨w, rfl⟩⟩).val =
      word n D (w ++ [k]) := by
  funext M
  apply LinearMap.ext
  intro x
  rw [preSq_apply, word_append_singleton]

end HigherToposTheory.WielandUnstableSquares
