module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Splitting the sum over unpaired shuffle faces
-/

open Finset

namespace HigherToposTheory.WielandTower.GridPartition

/-- Split a mod-two sum over a subtype into sums over two disjoint parts. -/
public theorem sum_split {I : Type} [Fintype I] (f : I → ZMod 2) (P Q R : I → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (h : ∀ i, P i ↔ Q i ∨ R i) (hd : ∀ i, Q i → R i → False) :
    ∑ i : {i // P i}, f i.val =
      (∑ i : {i // Q i}, f i.val) + ∑ i : {i // R i}, f i.val := by
  have d : Disjoint (univ.filter Q) (univ.filter R) :=
    disjoint_filter.mpr fun i _ => hd i
  rw [← sum_subtype ((univ.filter Q).disjUnion (univ.filter R) d) (by simp [h]) f,
    sum_disjUnion, sum_subtype _ (p := Q) (by simp), sum_subtype _ (p := R) (by simp)]

end HigherToposTheory.WielandTower.GridPartition
