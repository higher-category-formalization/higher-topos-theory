module

public import HigherToposTheory.Chapter7.WielandCylinderAdd
public import HigherToposTheory.Chapter7.WielandRelativeComposition
public import HigherToposTheory.Chapter7.WielandRelativeLoopSum
public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Addition of representatives along the loop unit

For HTT Warning 7.2.2.31, the addition step of free induction compares
the sums on the entire shifted product relative to its basepoint.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private theorem descent_add_cast {X : SSet.{0}} (A : X.Subcomplex) {m n : ℕ}
    (e : n = m - 1) {K L : X ⊗ Δ[1] ⟶ EM m} {a b : X ⟶ EM n}
    (h : RelativeDescent A m K (a ≫ eqToHom (congrArg EM e)))
    (h2 : RelativeDescent A m L (b ≫ eqToHom (congrArg EM e)))
    (ha : A.ι ≫ a = emZero n) (hb : A.ι ≫ b = emZero n) :
    RelativeDescent A m (emAdd K L) (emAdd a b ≫ eqToHom (congrArg EM e)) := by
  subst n
  simp only [eqToHom_refl, Category.comp_id] at h h2 ⊢
  cases m with
  | zero =>
    rw [RelativeDescent] at h h2 ⊢
    rw [h, h2, emAdd_self]
  | succ m =>
    rw [RelativeDescent] at h h2 ⊢
    exact (h.emAdd h2).trans_kan (relative_loopCoboundary_add A a b ha hb).symm_kan

/-- Adding two pairs of compatible representatives preserves descent along
the loop unit, including when the upper degree is zero. -/
theorem UnitDescent.add {ι : Type} {d : ι → ℕ} {t k : ℕ}
    {q q2 : gem (fun i => d i - t) ⟶ EM (k - t)}
    {r r2 : gem (fun i => d i - (t + 1)) ⟶ EM (k - (t + 1))}
    (h : UnitDescent d t k q r) (h2 : UnitDescent d t k q2 r2)
    (hr : r.app _ (gemPoint _) = zeroVertex (ZMod 2) _)
    (hr2 : r2.app _ (gemPoint _) = zeroVertex (ZMod 2) _) :
    UnitDescent d t k (emAdd q q2) (emAdd r r2) := by
  unfold UnitDescent at h h2 ⊢
  rw [comp_emAdd, comp_emAdd]
  refine descent_add_cast _ (Nat.sub_sub k t 1).symm h h2 ?_ ?_
  · rw [Subcomplex.ofSimplex_ι, const_comp, hr]
    rfl
  · rw [Subcomplex.ofSimplex_ι, const_comp, hr2]
    rfl

end HigherToposTheory.WielandTower
