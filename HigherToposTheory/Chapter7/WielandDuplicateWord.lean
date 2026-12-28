module

public import HigherToposTheory.Chapter7.WielandDuplicateInput
public import HigherToposTheory.Chapter7.WielandDuplicateSquare
public import HigherToposTheory.Chapter7.WielandOperationNaturality
import Mathlib.Algebra.BigOperators.Pi

/-!
# Precomposing a test operation with a square

For the tensor extension argument related to HTT Warning 7.2.2.31, duplication
commutes with squares on symmetric inputs. Each suffix of a word tested
on the product of the labelled variables supplies such an input.
-/

namespace HigherToposTheory.WielandUnstableSquares

private theorem testOp_transport {m n D : ℕ}
    (L : ∀ d, (Level m d → ZMod 2) →ₗ[ZMod 2] (Level n d → ZMod 2))
    (hsq : ∀ j d f, SymmetricTest f →
      L (d + j) ((tupleAction m).sq j d f) = (tupleAction n).sq j d (L d f))
    (T : OpSpan m D) :
    L D (testOp m D T) =
      T.val ⟨tupleAction n, tuple_adem n⟩ (L m (fun _ => 1)) := by
  obtain ⟨T, hT⟩ := T
  change L D (T ⟨tupleAction m, tuple_adem m⟩ (fun _ => 1)) =
    T ⟨tupleAction n, tuple_adem n⟩ (L m (fun _ => 1))
  induction hT using Submodule.span_induction with
  | mem U h =>
    clear T
    obtain ⟨w, rfl⟩ := h
    by_cases hd : m + w.sum = D
    · subst D
      induction w with
      | nil => rw [List.sum_nil, Nat.add_zero, word_nil, word_nil]
      | cons j w ih =>
        rw [List.sum_cons, Nat.add_comm j, ← Nat.add_assoc, word_cons, word_cons]
        exact (hsq j (m + w.sum) _ (testOp_symmetric
          (n := m) (D := m + w.sum) ⟨_, Submodule.subset_span ⟨w, rfl⟩⟩)).trans
            (congrArg ((tupleAction n).sq j (m + w.sum)) ih)
    · rw [word_eq_zero_of_ne hd]
      exact map_zero (L D)
  | zero => exact map_zero (L D)
  | add T U _ _ ht hu => exact (map_add (L D) _ _).trans (congrArg₂ (· + ·) ht hu)
  | smul a T _ ht => exact (map_smul (L D) a _).trans (congrArg (a • ·) ht)

private theorem dupPull_start (n k : ℕ) :
    (tupleAction n).sq k n (fun _ => 1) =
      ∑ s : {s : Finset (Fin n) // s.card = k},
        dupPull s.val s.property (D := n + k) (fun _ => 1) := by
  classical
  funext y
  rw [tuple_start_sq_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : DupGood s.val y.val <;> simp [dupPull, h]

/-- Precomposing by a square sums the coefficients over the choices of
labelled variables to duplicate. -/
public theorem testOp_preSq {n k D : ℕ}
    (T : OpSpan (n + k) D) (y : Level n D) :
    testOp n D (preSq n k D T) y =
      ∑ s : {s : Finset (Fin n) // s.card = k},
        dupPull s.val s.property (testOp (n + k) D T) y := by
  change T.val ⟨tupleAction n, tuple_adem n⟩ ((tupleAction n).sq k n (fun _ => 1)) y = _
  rw [dupPull_start, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact congrFun (testOp_transport (fun _ => dupPull s.val s.property)
    (fun j _ _ hf => dupPull_sq s.val s.property j hf) T).symm y

end HigherToposTheory.WielandUnstableSquares
