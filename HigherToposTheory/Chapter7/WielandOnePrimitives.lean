module

public import HigherToposTheory.Chapter7.WielandMixedFlip
public import HigherToposTheory.Chapter7.WielandMixedInvolution
public import HigherToposTheory.Chapter7.WielandMixedEndpoints
public import HigherToposTheory.Chapter7.WielandMixedInterior
public import HigherToposTheory.Chapter7.WielandMixedFixed
public import HigherToposTheory.Chapter7.WielandMixedCollapse
public import HigherToposTheory.Chapter7.WielandSuspensionKernel

/-!
# Primitive classes on the degree-one coordinate

For HTT Warning 7.2.2.31 the complementary words define a cycle in each
weight. The two endpoint faces match by rotation. Interior faces match by
transposition, and a fixed pair of equal letters collapses in both factors.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The mixed faces pair in every dimension and weight. -/
def mixedPairing (m p : ℕ) : MixedPairing m p where
  flip := mixedFlip
  involutive := mixedFlip_involutive m p
  same := by
    rintro ⟨s, j⟩
    induction j using Fin.cases with
    | zero =>
      rw [mixedFlip_first]
      exact mixed_endpoints s
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, mixedFlip_last]
        have he := mixed_endpoints (moveLetters (finRotate (m+1)) s)
        have e : moveLetters (finRotate (m+1)).symm (moveLetters (finRotate (m+1)) s) = s :=
          moveLetters_cancel (finRotate (m+1)).symm s
        rw [e] at he
        exact he.symm
      | cast i =>
        rw [mixedFlip_inner]
        exact mixed_interior s i
  degenerate := by
    rintro ⟨s, j⟩ h
    induction j using Fin.cases with
    | zero =>
      rw [mixedFlip_first] at h
      have e := congrArg Prod.snd h
      have he : Fin.last (m+1) = 0 := e
      have := congrArg Fin.val he
      simp at this
    | succ j =>
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, mixedFlip_last] at h
        have e := congrArg Prod.snd h
        have he : Fin.last (m+1) = 0 := e.symm
        have := congrArg Fin.val he
        simp at this
      | cast i =>
        rw [mixedFlip_inner] at h
        obtain ⟨hx, hy⟩ := mixed_fixed_edges s i (congrArg Prod.fst h)
        exact mixed_collapse _ _ i hx hy

/-- Positive-degree primitive operations on K(ℤ/2,1) are sums of square words. -/
theorem one_primitive (k : ℕ) (hk : 0 < k) (a : PointH (zeroVertex (ZMod 2) 1) k)
    (ha : UnaryPrimitive a) : UnarySquareSpan 1 k a := by
  obtain _ | m := k
  · omega
  exact one_primitive_of_pairings (fun p _ _ _ => ⟨mixedPairing m p⟩) a ha

/-- For the single-coordinate tower only primitive classifications in
generator degrees greater than one remain as inputs. -/
theorem unary_generation_above_one
    (low : ∀ m j, j ≤ m → ∀ a, UnaryGenerated m j a)
    (hp : ∀ n, 1 < n → ∀ k, n < k → ∀ u : PointH (zeroVertex (ZMod 2) n) k,
      UnaryPrimitive u → UnarySquareSpan n k u)
    (hd : ∀ n, 0 < n → ∀ k, n < k → ∀ a, unarySuspension n k a = 0 →
      UnaryDecomposable (n+1) (k+1) a)
    (m : ℕ) (hm : 0 < m) (j : ℕ) : ∀ a, UnaryGenerated m j a := by
  refine unary_generation_of_decomposables low ?_ hd m hm j
  intro n hn k hk a ha
  by_cases h : n = 1
  · subst n
    exact one_primitive k (by omega) a ha
  exact hp n (by omega) k hk a ha

end HigherToposTheory.WielandTower
