module

public import HigherToposTheory.Chapter7.WielandPowerInduction
public import HigherToposTheory.Chapter7.WielandSmallerTriple
import HigherToposTheory.Chapter7.WielandPowerSplit
import HigherToposTheory.Chapter7.WielandLeadingSquare
import HigherToposTheory.Chapter7.WielandPairSpan
import HigherToposTheory.Chapter7.WielandPairRight
import HigherToposTheory.Chapter7.WielandTupleAdem

/-!
# Universal Adem tests at powers of two

A nonpower splits off a smaller square with leading coefficient one.
The two ways of expanding the resulting triple give admissible words
on the given action paired with the tuple action. The tuple component
detects their difference without any Adem assumption at the new index.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

private theorem cast_mem {M : SquareAction} {n d D : ℕ} {x : M.grade n}
    {v : M.grade d} (h : d = D) (hv : v ∈ rawSpan M n d x) :
    (h ▸ v : M.grade D) ∈ rawSpan M n D x := by
  subst D
  exact hv

private theorem of_cast_mem {M : SquareAction} {n d D : ℕ} {x : M.grade n}
    {v : M.grade d} (h : d = D) (hv : (h ▸ v : M.grade D) ∈ rawSpan M n D x) :
    v ∈ rawSpan M n d x := by
  subst D
  exact hv

private theorem left_mem {M : SquareAction} {a b n : ℕ} (hs : SmallerAdem M a)
    (hp : 0 < a) (hn : ¬ ∃ k : ℕ, a = 2 ^ k) (hab : a < 2 * b) (x : M.grade n) :
    M.sq a (n+b) (M.sq b n x) ∈ rawSpan M n (n+b+a) x := by
  obtain ⟨r, s, rfl, hr, hrs, hc⟩ := power_split hp hn
  have hl := smaller_triple hs hab rfl hr (by omega) x
  have h := leading_square hr hrs hc (M.sq b n x)
    (hs r s (by omega) (by omega) _ _) (rawSpan M n (n+b+s+r) x) hl (by
      intro t ht htr
      unfold SquareAction.composite
      exact cast_mem _ (smaller_triple hs hab (by omega : r+s = r+s-t+t)
        (by omega) ht x))
  simp only [SquareAction.composite, M.sq_zero] at h
  exact of_cast_mem (by omega : n+b+(r+s) = n+b+s+r) h

private theorem difference_mem (M N : SquareAction) {a b n : ℕ} (hs : SmallerAdem M a)
    (hp : 0 < a) (hn : ¬ ∃ k : ℕ, a = 2 ^ k) (hab : a < 2*b)
    (x : M.grade n) (y : N.grade n) (hN : N.Adem) :
    (M.sq a (n+b) (M.sq b n x) - ademRight M a b n x, (0 : N.grade (n+b+a))) ∈
      rawSpan (pairAction M N) n (n+b+a) (x,y) := by
  have ht : N.sq a (n+b) (N.sq b n y) = ademRight N a b n y := hN a b hab n y
  have hm := (rawSpan (pairAction M N) n (n+b+a) (x,y)).sub_mem
    (left_mem (n := n) (smaller_pair hs hN) hp hn hab (x,y))
    (ademRight_mem (pairAction M N) (n := n) hab (x,y))
  rw [pair_right] at hm
  change (M.sq a (n+b) (M.sq b n x) - ademRight M a b n x,
    N.sq a (n+b) (N.sq b n y) - ademRight N a b n y) ∈
      rawSpan (pairAction M N) n (n+b+a) (x,y) at hm
  rwa [ht, sub_self] at hm

/-- At a positive nonpower of two the smaller left indices suffice. -/
theorem ademAt_nonpower (M : SquareAction) (a : ℕ) (hs : SmallerAdem M a)
    (hp : 0 < a) (hn : ¬ ∃ k : ℕ, a = 2 ^ k) (b : ℕ) (hab : a < 2*b)
    (n : ℕ) (x : M.grade n) : M.AdemAt a b n x := by
  change M.sq a (n+b) (M.sq b n x) = ademRight M a b n x
  apply sub_eq_zero.mp
  exact pair_span_detect x _ (difference_mem M (tupleAction n) hs hp hn hab x
    (fun _ => 1) (tuple_adem n))

/-- It suffices to test left indices 2, 4, 8, … on the universal classes. -/
theorem remainingAdem_iff_powers :
    RemainingAdem ↔ ∀ k b n : ℕ, 1 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n →
      UniversalAdem (2 ^ k) b n :=
  remainingAdem_iff_powers_of_step ademAt_nonpower

end HigherToposTheory.WielandTower
