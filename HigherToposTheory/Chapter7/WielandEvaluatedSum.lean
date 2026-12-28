module

public import HigherToposTheory.Chapter7.WielandPointEvaluation

/-!
# Zero and addition for evaluated realizations

For HTT Warning 7.2.2.31, the additive steps of free module induction preserve
evaluation on the specified pointed object and strict vanishing below the shift.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι : Type}

/-- The constant zero map realizes zero on all three tests. -/
theorem realizesAt_zero (x : X _⦋0⦌) (d : ι → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t) (k : ℕ) :
    RealizesAt x d t p hp A k 0 (emZero (k - t)) where
  toRealizes := realizes_zero d t k
  low _ := rfl
  value hk := by
    rw [map_zero]
    exact pointRep_zero x (k - t)

/-- Adding the realizing maps preserves their prescribed pointed evaluation. -/
theorem RealizesAt.add {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} {k : ℕ} {v w : (freeOn d).grade k}
    {q r : gem (fun i => d i - t) ⟶ EM (k - t)}
    (h : RealizesAt x d t p hp A k v q) (h2 : RealizesAt x d t p hp A k w r) :
    RealizesAt x d t p hp A k (v + w) (emAdd q r) where
  toRealizes := h.toRealizes.add h2.toRealizes
  low hk := by rw [h.low hk, h2.low hk, emAdd_self]
  value hk := by
    rw [map_add]
    exact (pointRep_add x (p ≫ q) ((congrArg (q.app _) hp).trans h.point)
      (p ≫ r) ((congrArg (r.app _) hp).trans h2.point) _).trans
        (congrArg₂ (· + ·) (h.value hk) (h2.value hk))

end HigherToposTheory.WielandTower
