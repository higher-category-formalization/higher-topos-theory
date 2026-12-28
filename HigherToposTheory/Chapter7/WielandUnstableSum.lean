module

public import HigherToposTheory.Chapter7.WielandUnstableSquares
public import Mathlib.Algebra.DirectSum.Module

/-!
# Direct sums of unstable modules

The free modules used in projective resolutions for the Sullivan argument
toward HTT Warning 7.2.2.31 have one summand for each graded generator.
Finite support lets us check the Adem relations on these summands.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.TensorResolution

open DirectSum
open scoped Classical

variable {ι : Type} (P : ι → UnstableModule)

/-- Apply a square within each summand and include the result in the new degree. -/
noncomputable def sumSq (a n : ℕ) :
    (⨁ i, (P i).grade n) →ₗ[ZMod 2] (⨁ i, (P i).grade (n + a)) :=
  DirectSum.toModule (ZMod 2) ι _ fun i =>
    (lof (ZMod 2) ι (fun j => (P j).grade (n + a)) i).comp ((P i).sq a n)

private theorem sumSq_of (a n : ℕ) (i : ι) (x : (P i).grade n) :
    sumSq P a n (DirectSum.of (fun j => (P j).grade n) i x) =
      DirectSum.of (fun j => (P j).grade (n + a)) i ((P i).sq a n x) := by
  simp only [sumSq, ← lof_eq_of (ZMod 2), toModule_lof, LinearMap.comp_apply]

/-- The square action on the sum before checking the Adem relations. -/
noncomputable abbrev sumAction : SquareAction where
  grade n := ⨁ i, (P i).grade n
  sq := sumSq P
  sq_zero n x := by
    induction x using DirectSum.induction_on with
    | zero => exact map_zero _
    | of i x =>
      rw [sumSq_of, (P i).sq_zero]
      rfl
    | add x y hx hy => rw [map_add, hx, hy]
  unstable h x := by
    induction x using DirectSum.induction_on with
    | zero => exact map_zero _
    | of i x => rw [sumSq_of, (P i).unstable h, map_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]

private theorem composite_of (a b n d : ℕ) (h : n + b + a = d) (i : ι)
    (x : (P i).grade n) :
    (sumAction P).composite a b n d h (DirectSum.of (fun j => (P j).grade n) i x) =
      lof (ZMod 2) ι (fun j => (P j).grade d) i ((P i).composite a b n d h x) := by
  subst d
  simp only [SquareAction.composite, sumAction, lof_eq_of]
  rw [sumSq_of, sumSq_of]

private theorem composite_add (M : SquareAction) (a b n d : ℕ) (h : n + b + a = d)
    (x y : M.grade n) :
    M.composite a b n d h (x + y) = M.composite a b n d h x + M.composite a b n d h y := by
  subst d
  simp [SquareAction.composite]

private theorem composite_zero (M : SquareAction) (a b n d : ℕ) (h : n + b + a = d) :
    M.composite a b n d h 0 = 0 := by
  subst d
  simp [SquareAction.composite]

/-- The degreewise direct sum with squares acting on each summand. -/
noncomputable def moduleSum : UnstableModule where
  toSquareAction := sumAction P
  adem := by
    intro a b h n x
    induction x using DirectSum.induction_on with
    | zero => simp [composite_zero]
    | of i x =>
      simp only [composite_of]
      change sumSq P a _ (sumSq P b _ _) = _
      rw [sumSq_of, sumSq_of, (P i).adem a b h]
      simp only [← lof_eq_of (ZMod 2), map_sum, map_smul]
    | add x y hx hy =>
      rw [map_add, map_add, hx, hy, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [composite_add, smul_add]

/-- The canonical inclusion of a summand commutes with every square. -/
noncomputable def sumIn (i : ι) : (P i).Hom (moduleSum P) where
  map n := lof (ZMod 2) ι (fun j => (P j).grade n) i
  comm_sq a n x := by
    exact (sumSq_of P a n i x).symm

end HigherToposTheory.WielandUnstableSquares.TensorResolution
