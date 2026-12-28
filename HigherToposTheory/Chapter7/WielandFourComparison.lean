module

public import HigherToposTheory.Chapter7.WielandFourRow
public import HigherToposTheory.Chapter7.WielandFourMixed

/-!
# The weighted cochain comparison on four faces

Each row adds the paired off-diagonal terms to the diagonal. A
primitive for the sum of the two expanded rows is exactly the
comparison required by the mixed correction.
-/

@[expose] public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.FourFace
open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A full row, evaluated on the four faces selected by the cuts. -/
noncomputable def fullRow {b n j l : ℕ} (h : j+l+b+2 = 3*n)
    {m : SimplexCategory} (c : Co n m) : Co (n+b+2) m :=
  row b j c + ∑ z : MixIndex j l n, mixIndexWeight z • pair (mixIndexPair h z) c

/-- Compare the two orders of the cuts, retaining all four factors. -/
def Boundary (b n j l : ℕ) (h : j+l+b+2 = 3*n) : Prop :=
  ∃ p : EM n ⟶ cochains (ZMod 2) (n+b+1),
    ∀ {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m),
      cobdry (p.app m x).1 =
        fullRow h x.1.1 + fullRow (j := l) (l := j) (b := b) (by omega) x.1.1

/-- The four-face expansion preserves the geometric obligation in both directions. -/
theorem boundary_iff (b n j l : ℕ) (h : j+l+b+2 = 3*n) :
    Boundary b n j l h ↔ MixComparison b n j l h := by
  unfold Boundary MixComparison
  apply exists_congr
  intro p
  apply forall_congr'
  intro m
  apply forall_congr'
  intro x
  simp only [fullRow, row_eq, pair_eq]
  rw [add_add_add_comm]

/-- An explicit primitive for each four-face comparison removes the left-two tests. -/
theorem remainingAdem_iff_four_of_boundary
    (hc : ∀ (b n : ℕ) (_hb : 2 ≤ b) (_hn : b ≤ n) (_hd : 3 ≤ n) (j : ℕ) (_hj : j ≤ n-b),
      Boundary b n j (2*n-2+(n-b)-j) (by omega)) :
    RemainingAdem ↔ ∀ k b n : ℕ, 2 ≤ k → 2 ^ k < 2 * b → 2 ≤ b → b ≤ n → 3 ≤ n →
      UniversalAdem (2 ^ k) b n := by
  apply remainingAdem_iff_four_of_mixComparison
  intro b n hb hn hd j hj
  exact (boundary_iff _ _ _ _ _).mp (hc b n hb hn hd j hj)

end HigherToposTheory.WielandTower.FourFace
