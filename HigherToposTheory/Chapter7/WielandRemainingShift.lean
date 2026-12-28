module

public import HigherToposTheory.Chapter7.WielandGlobalAdem
public import HigherToposTheory.Chapter7.WielandExtractBase

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares

/-- Transfer a row comparison to any decomposition of the same total square index. -/
theorem tri_shift (M : SquareAction) (a b c n : ℕ) (x : M.grade n) (hc : c + 2 = b + a)
    (j l : ℕ) (hs : triSum (triEntry M c n x) j = triSum (triEntry M c n x) l) :
    triSum (Extract.entry M a b n x) j = triSum (Extract.entry M a b n x) l := by
  -- Vary the total increase and the output grade independently of their decompositions.
  let row (k d : ℕ) (hd : n + k = d) (s : ℕ) : M.grade d :=
    if h : s ≤ n ∧ n - s ≤ k then
      M.composite (k - (n - s)) (n - s) n d (by omega) x
    else 0
  have shift (k d : ℕ) (hk : c + 2 = k) (hd : n + c + 2 = d) :
      triSum (row k d (by omega)) j = triSum (row k d (by omega)) l := by
    subst k d
    exact hs
  exact shift (b + a) (n + b + a) hc (by omega)

end HigherToposTheory.WielandTower
