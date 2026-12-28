module

public import HigherToposTheory.Chapter7.WielandOperationBasis
public import HigherToposTheory.Chapter7.WielandSplitLabels

/-!
# Lifting tests from the low labels

For the tensor extension argument related to
[HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
a test in degree `l` gives a symmetric test in degree `2 ^ (B + l + 1) + l`.
Only tuples with the prescribed number of low labels contribute.
-/

namespace HigherToposTheory.WielandUnstableSquares

/-- Extend a test by zero outside the stratum with exactly `b` low labels. -/
@[expose] public noncomputable def splitTest (l b : ℕ) {B d : ℕ} (hd : d ≤ B) :
    OpSpan b l →ₗ[ZMod 2] (Level d (2 ^ (B + l + 1) + l) → ZMod 2) where
  toFun T v := if h : (lowSet l v.val).card = b then
      testOp b l T (h ▸ lowTuple hd v) else 0
  map_add' T U := by
    funext v
    by_cases h : (lowSet l v.val).card = b <;> simp [h]
  map_smul' c T := by
    funext v
    by_cases h : (lowSet l v.val).card = b <;> simp [h]

private theorem test_eq_of_relabel {l b m n : ℕ} {f : Level b l → ZMod 2}
    (hf : SymmetricTest f) (x : Level m l) (y : Level n l)
    (e : Fin n ≃ Fin m) (he : y.val = x.val ∘ e) :
    (if h : m = b then f (h ▸ x) else 0) =
      (if h : n = b then f (h ▸ y) else 0) := by
  obtain rfl := Fin.equiv_iff_eq.mp ⟨e⟩
  by_cases h : n = b
  · subst b
    simpa using hf x y ⟨e, he⟩
  · simp [h]

variable {B d l b : ℕ}

/-- The order chosen for the low labels has no effect on the lifted test. -/
public theorem splitTest_symmetric (hd : d ≤ B) (T : OpSpan b l) :
    SymmetricTest (splitTest l b hd T) := by
  intro x y h
  obtain ⟨e, he⟩ := lowTuple_perm hd x y h
  exact test_eq_of_relabel (testOp_symmetric T) (lowTuple hd x) (lowTuple hd y) e he

/-- On concatenated tuples the lift detects the size of the low block and
recovers the original test independently of the high block. -/
public theorem splitTest_joinLevel {a c : ℕ} (hd : a + c ≤ B) (T : OpSpan b l)
    (u : Level a (2 ^ (B + l + 1))) (v : Level c l) :
    splitTest l b hd T (joinLevel u v) =
      if h : c = b then testOp b l T (h ▸ v) else 0 := by
  obtain ⟨e, he⟩ := lowTuple_joinLevel hd u v
  exact test_eq_of_relabel (testOp_symmetric T) (lowTuple hd (joinLevel u v)) v e he

/-- The unique operation whose coefficients are the lifted test. -/
@[expose] public noncomputable def splitOp (l b : ℕ) {B d : ℕ} (hd : d ≤ B) :
    OpSpan b l →ₗ[ZMod 2] OpSpan d (2 ^ (B + l + 1) + l) :=
  (testOpEquiv d _).symm.toLinearMap.comp
    ((splitTest l b hd).codRestrict (symmetricTests d _) (splitTest_symmetric hd))

@[simp] public theorem testOp_splitOp (hd : d ≤ B) (T : OpSpan b l) :
    testOp d (2 ^ (B + l + 1) + l) (splitOp l b hd T) = splitTest l b hd T :=
  testOp_testOpEquiv_symm ⟨_, splitTest_symmetric hd T⟩

end HigherToposTheory.WielandUnstableSquares
