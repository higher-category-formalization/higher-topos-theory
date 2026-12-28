module

public import HigherToposTheory.Chapter7.BrownGitlerWords

/-!
# The prime-two Brown–Gitler module

For the Sullivan argument in HTT Warning 7.2.2.31, we construct the unstable
module `J(n)` and the morphism into it associated to a degree-`n` functional.
Each relation is an equality of linear maps, so it suffices to verify it on
records, where it follows from the same relation in the source module.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

private theorem agree_on_grade {n k d : ℕ} (f g : grade n k →ₗ[ZMod 2] grade n d)
    (h : ∀ (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2) (y : M.grade k),
      f (lift n M φ k y) = g (lift n M φ k y)) (x : grade n k) : f x = g x := by
  induction x using grade_induction n k with
  | gen M φ y => exact h M φ y
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul c x hx => rw [map_smul, map_smul, hx]

theorem sq_zero (n k : ℕ) (x : grade n k) : sq n 0 k x = x := by
  refine agree_on_grade (sq n 0 k) LinearMap.id ?_ x
  intro M φ y
  rw [sq_lift, M.sq_zero]
  rfl

theorem unstable (n : ℕ) {i k : ℕ} (h : k < i) (x : grade n k) : sq n i k x = 0 := by
  refine agree_on_grade (sq n i k) 0 ?_ x
  intro M φ y
  rw [sq_lift, M.unstable h, map_zero]
  rfl

/-- The square action on word records before imposing the Adem relations. -/
def action (n : ℕ) : SquareAction where
  grade k := grade n k
  sq := sq n
  sq_zero := sq_zero n
  unstable := unstable n

/-- Transport a pair of squares to a fixed degree while retaining linearity. -/
private def pair (n a b k d : ℕ) (h : k + b + a = d) :
    grade n k →ₗ[ZMod 2] grade n d :=
  h ▸ (sq n a (k + b)).comp (sq n b k)

private theorem pair_apply (n a b k d : ℕ) (h : k + b + a = d) (x : grade n k) :
    pair n a b k d h x = (action n).composite a b k d h x := by
  subst d
  rfl

private theorem composite_lift (n : ℕ) (M : UnstableModule)
    (φ : M.grade n →ₗ[ZMod 2] ZMod 2) (a b k d : ℕ) (h : k + b + a = d) (x : M.grade k) :
    (action n).composite a b k d h (lift n M φ k x) =
      lift n M φ d (M.composite a b k d h x) := by
  subst d
  change sq n a (k + b) (sq n b k (lift n M φ k x)) = _
  rw [sq_lift, sq_lift]
  rfl

/-- The Adem relations descend from the source modules of the records. -/
theorem adem (n : ℕ) : (action n).Adem := by
  intro a b hab k x
  change grade n k at x
  let rhs : grade n k →ₗ[ZMod 2] grade n (k + b + a) :=
    ∑ j : Fin (a / 2 + 1), ((b - j.val - 1).choose (a - 2 * j.val) : ZMod 2) •
      pair n (a + b - j.val) j.val k (k + b + a) (by omega)
  have eq := agree_on_grade ((sq n a (k + b)).comp (sq n b k)) rhs
  suffices h : ∀ (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2) (y : M.grade k),
      sq n a (k + b) (sq n b k (lift n M φ k y)) = rhs (lift n M φ k y) by
    simpa only [rhs, LinearMap.sum_apply, LinearMap.smul_apply, pair_apply,
      LinearMap.comp_apply] using! eq h x
  intro M φ y
  rw [sq_lift, sq_lift, M.adem a b hab]
  simp only [rhs, LinearMap.sum_apply, LinearMap.smul_apply, pair_apply, composite_lift,
    map_sum, map_smul]

/-- The Brown–Gitler unstable module `J(n)` at the prime two. -/
def representer (n : ℕ) : UnstableModule where
  toSquareAction := action n
  adem := adem n

/-- The morphism to `J(n)` recording the functional on all words of squares. -/
def classify (n : ℕ) (M : UnstableModule) (φ : M.grade n →ₗ[ZMod 2] ZMod 2) :
    M.Hom (representer n) where
  map := lift n M φ
  comm_sq i k x := (sq_lift n M φ i k x).symm

end HigherToposTheory.WielandUnstableSquares.BrownGitler
