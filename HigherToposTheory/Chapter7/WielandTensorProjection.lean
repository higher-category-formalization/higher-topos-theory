module

public import HigherToposTheory.Chapter7.WielandOperationTest
public import HigherToposTheory.Chapter7.WielandPolynomialTensor
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Coefficients of square operations on polynomial tensors

For the tensor extension argument related to HTT Warning 7.2.2.31, each matrix
entry of an operation on the tensor must itself be a combination of square
words on the second factor, uniformly in the unstable module.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Extract the coefficient of `t^(e-l)` after applying `T` to `t^(d-b) ⊗ x`. -/
@[expose] public def tensorCut {d e : ℕ} (b : Fin (d + 1)) (l : Fin (e + 1))
    (T : Operations d e) : Operations b.val l.val := fun M =>
  (tensorProj M.toSquareAction e l).comp
    ((T (polynomialTensor M)).comp (tensorPure M.toSquareAction d b))

private theorem prepend_mem {n r : ℕ} (j : ℕ) {T : Operations n r}
    (hT : T ∈ Submodule.span (ZMod 2) (Set.range (word n r))) :
    (fun M : UnstableModule => (M.sq j r).comp (T M)) ∈
      Submodule.span (ZMod 2) (Set.range (word n (r + j))) := by
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨w, rfl⟩ := h
    by_cases hw : n + w.sum = r
    · subst r
      exact Submodule.subset_span ⟨j :: w, funext fun M =>
        LinearMap.ext fun x => word_cons n j w M x⟩
    · simp [word_eq_zero_of_ne hw]
      exact Submodule.zero_mem _
  | zero => simp only [Pi.zero_apply, LinearMap.comp_zero]; exact Submodule.zero_mem _
  | add U V _ _ hu hv =>
    simpa only [Pi.add_apply, LinearMap.comp_add, ← Pi.add_def] using
      Submodule.add_mem _ hu hv
  | smul a U _ hu =>
    simpa only [Pi.smul_apply, LinearMap.comp_smul, ← Pi.smul_def] using
      Submodule.smul_mem _ a hu

private theorem block_mem {n r c : ℕ} (d k : ℕ) {T : Operations n r}
    (hT : T ∈ Submodule.span (ZMod 2) (Set.range (word n r))) :
    (fun M : UnstableModule => (tensorBlock M.toSquareAction d k r c).comp (T M)) ∈
      Submodule.span (ZMod 2) (Set.range (word n c)) := by
  by_cases h : r ≤ c ∧ c - r ≤ k
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h.1
    convert Submodule.smul_mem _ ((d - r).choose (k - (r + j - r)) : ZMod 2)
      (prepend_mem j hT) using 1
    funext M
    apply LinearMap.ext
    intro x
    simp only [tensorBlock, ite_eq_left h, LinearMap.comp_apply, LinearMap.smul_apply,
      sqTo_add, Pi.smul_apply]
  · simp only [tensorBlock, ite_eq_right h, LinearMap.zero_comp]
    exact Submodule.zero_mem _

private theorem cut_word_mem {d e : ℕ} (b : Fin (d + 1)) (l : Fin (e + 1)) (w : List ℕ) :
    tensorCut b l (word d e w) ∈ Submodule.span (ZMod 2) (Set.range (word b.val l.val)) := by
  by_cases hw : d + w.sum = e
  case neg =>
    rw [word_eq_zero_of_ne hw]
    convert Submodule.zero_mem _ using 1
    funext M
    exact LinearMap.ext fun x => map_zero (tensorProj M.toSquareAction e l)
  revert e
  induction w with
  | nil =>
    intro e l he
    simp only [List.sum_nil, Nat.add_zero] at he
    subst e
    by_cases h : l = b
    · subst l
      apply Submodule.subset_span
      refine ⟨[], funext fun M => LinearMap.ext fun x => ?_⟩
      rw [word_nil]
      exact ((congrArg (tensorProj M.toSquareAction d b)
        (word_nil d (polynomialTensor M) (tensorPure M.toSquareAction d b x))).trans
          (by simp [tensorProj, tensorPure])).symm
    · convert Submodule.zero_mem _ using 1
      funext M
      exact LinearMap.ext fun x => (congrArg (tensorProj M.toSquareAction d l)
        (word_nil d (polynomialTensor M) (tensorPure M.toSquareAction d b x))).trans
          (by simp [tensorProj, tensorPure, h])
  | cons k w ih =>
    intro e l he
    have he' : d + w.sum + k = e := by rw [List.sum_cons] at he; omega
    clear he
    subst e
    have step : tensorCut b l (word d (d + w.sum + k) (k :: w)) =
        ∑ r : Fin (d + w.sum + 1), fun M : UnstableModule =>
          (tensorBlock M.toSquareAction (d + w.sum) k r.val l.val).comp
            (tensorCut b r (word d (d + w.sum) w) M) := by
      funext M
      apply LinearMap.ext
      intro x
      rw [Finset.sum_apply, LinearMap.sum_apply]
      exact (congrArg (tensorProj M.toSquareAction _ l)
        (word_cons d k w (polynomialTensor M) (tensorPure M.toSquareAction d b x))).trans
          (tensorSq_apply M.toSquareAction k _ _ l)
    rw [step]
    exact Submodule.sum_mem _ fun r _ => block_mem _ _ (ih r rfl)

/-- Every coefficient of a linear combination of words on the polynomial tensor
is a linear combination of words on the second factor. -/
public theorem tensorCut_mem {d e : ℕ} (b : Fin (d + 1)) (l : Fin (e + 1)) (T : OpSpan d e) :
    tensorCut b l T.val ∈ Submodule.span (ZMod 2) (Set.range (word b.val l.val)) := by
  obtain ⟨T, hT⟩ := T
  change tensorCut b l T ∈ _
  induction hT using Submodule.span_induction with
  | mem T h =>
    obtain ⟨w, rfl⟩ := h
    exact cut_word_mem b l w
  | zero =>
    convert Submodule.zero_mem _ using 1
    funext M
    exact LinearMap.ext fun x => map_zero (tensorProj M.toSquareAction e l)
  | add U V _ _ hu hv =>
    convert Submodule.add_mem _ hu hv using 1
    funext M
    exact LinearMap.ext fun x => map_add (tensorProj M.toSquareAction e l)
      (U (polynomialTensor M) (tensorPure M.toSquareAction d b x))
      (V (polynomialTensor M) (tensorPure M.toSquareAction d b x))
  | smul a U _ hu =>
    convert Submodule.smul_mem _ a hu using 1
    funext M
    exact LinearMap.ext fun x => map_smul (tensorProj M.toSquareAction e l) a
      (U (polynomialTensor M) (tensorPure M.toSquareAction d b x))

end HigherToposTheory.WielandUnstableSquares
