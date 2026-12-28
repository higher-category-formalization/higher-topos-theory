module

public import HigherToposTheory.Chapter7.WielandRealizeGenerator
public import HigherToposTheory.Chapter7.WielandTruncatedOperation
public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Descent of free generators along the loop unit

For HTT Warning 7.2.2.31, the loop unit reads a projection on the entire
shifted product. Only a projection already in upper degree zero requires
replacing the lower projection by the constant map.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

private theorem descent_truncated {Z : SSet.{0}} (A : Z.Subcomplex) {m n : ℕ}
    (hm : m = 0) (hn : n = m - 1) (K : Z ⊗ Δ[1] ⟶ EM m) :
    RelativeDescent A m K (emZero n ≫ eqToHom (congrArg EM hn)) := by
  subst n
  subst m
  rfl

private theorem descent_coordinate {Z : SSet.{0}} (A : Z.Subcomplex) (m : ℕ)
    (hm : 0 < m) (f : Z ⟶ EM (m - 1)) :
    RelativeDescent A m (f ▷ Δ[1] ≫ loopUnitCoordinate m) f := by
  cases m with
  | zero => omega
  | succ n =>
    change Z ⟶ EM n at f
    rw [loopUnitCoordinate, comp_loopCoboundary, Category.comp_id f]
    exact RelCylinder.refl _ _

private theorem descent_projection {ι : Type} (D E : ι → ℕ) (he : E = fun j => D j - 1)
    (i : ι) (hi : 0 < D i) :
    RelativeDescent (.ofSimplex (gemPoint E)) (D i)
      (shiftLoopUnit D E he ▷ Δ[1] ≫ loopEval (gemPoint D) ≫ gemProjection D i)
      (gemProjection E i ≫ eqToHom (congrArg EM (congrFun he i))) := by
  subst E
  rw [shiftLoopUnit, loopUnit_eval, eqToHom_refl, Category.comp_id]
  exact descent_coordinate _ _ hi _

/-- A generator descends to its projection at the next shift when its upper
degree is positive, including when its lower degree is zero. -/
theorem unitDescent_gen {ι : Type} (d : ι → ℕ) (t : ℕ) (i : ι) :
    ∃ r, Realizes d (t + 1) (d i) (freeGen d i) r ∧
      UnitDescent d t (d i) (gemProjection (fun j => d j - t) i) r := by
  by_cases h : d i ≤ t
  · refine ⟨_, realizes_low d (t + 1) (d i) (freeGen d i) (Nat.lt_succ_of_le h), ?_⟩
    exact descent_truncated _ (Nat.sub_eq_zero_of_le h) (Nat.sub_sub (d i) t 1).symm _
  · refine ⟨_, realizes_gen d (t + 1) i, ?_⟩
    exact descent_projection (fun j => d j - t) _ (unitShiftDegrees d t) i
      (Nat.sub_pos_of_lt (lt_of_not_ge h))

end HigherToposTheory.WielandTower
