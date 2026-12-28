module

public import HigherToposTheory.Chapter7.WielandUnitDescent
public import HigherToposTheory.Chapter7.WielandRelativeSquare
import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Steenrod squares and descent along the loop unit

Above the shift, the upper degree is the successor of the lower degree.
The relative square comparison therefore applies even when the lower
representative has degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private theorem square_descent {Z : SSet.{0}} {A : Z.Subcomplex} {m n p l : ℕ}
    {K : Z ⊗ Δ[1] ⟶ EM m} {r : Z ⟶ EM n}
    (hn : n = m - 1) (hl : l = p - 1)
    (h : RelativeDescent A m K (r ≫ eqToHom (congrArg EM hn)))
    (hr : A.ι ≫ r = emZero n) (i : ℕ) (hm : 0 < m)
    (he : m + i = p) (he' : n + i = l) :
    RelativeDescent A p (K ≫ steenrodSq i m ≫ eqToHom (congrArg EM he))
      ((r ≫ steenrodSq i n ≫ eqToHom (congrArg EM he')) ≫ eqToHom (congrArg EM hl)) := by
  obtain rfl : n + 1 = m := by omega
  obtain rfl : n + i + 1 = p := by omega
  subst l
  simp only [eqToHom_refl, Category.comp_id, RelativeDescent] at h ⊢
  exact (h.postcomp (shiftedSq i n)).trans_kan (relative_loopCoboundary_shiftedSq i A r hr)

/-- Apply the specified square at both shifts while preserving descent on
the whole shifted product, relative to its basepoint. -/
theorem UnitDescent.sq_map {ι : Type} {d : ι → ℕ} {t k : ℕ}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)}
    {r : gem (fun j => d j - (t + 1)) ⟶ EM (k - (t + 1))}
    (h : UnitDescent d t k q r) (hr : r.app _ (gemPoint _) = zeroVertex (ZMod 2) _)
    (i : ℕ) (hk : t < k) (he : k - t + i = k + i - t)
    (he' : k - (t + 1) + i = k + i - (t + 1)) :
    UnitDescent d t (k + i)
      (q ≫ steenrodSq i (k - t) ≫ eqToHom (congrArg EM he))
      (r ≫ steenrodSq i (k - (t + 1)) ≫ eqToHom (congrArg EM he')) := by
  unfold UnitDescent at h ⊢
  have hz : (Subcomplex.ofSimplex (gemPoint (fun j => d j - (t + 1)))).ι ≫ r =
      emZero (k - (t + 1)) := by
    rw [Subcomplex.ofSimplex_ι, SSet.const_comp, hr]
    rfl
  simpa only [Category.assoc] using
    square_descent (Nat.sub_sub k t 1).symm (Nat.sub_sub (k + i) t 1).symm h hz i
      (Nat.sub_pos_of_lt hk) he he'

end HigherToposTheory.WielandTower
