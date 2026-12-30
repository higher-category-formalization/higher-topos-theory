module

public import HigherToposTheory.Chapter6.ToposCompactPullbackClosure
public import HigherToposTheory.Chapter6.ToposSectionProperties
public import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples: Pullback closure of compact objects in ∞-topoi at all regular ranks

Witnesses `IsInfinityTopos.exists_pullbackClosedCompactObjects_threshold` on two distinct
∞-topoi:
* the ∞-topos of spaces `spaces.{0}`, and
* the arrow ∞-topos `Fun(Δ[1], spaces.{0})`, which is a nontrivial presheaf ∞-topos.

In both cases, above the returned threshold `κ₀`, pullback closure of `τ`-compact objects holds
at **every** regular cardinal `τ ≥ κ₀`, including successor cardinals `Order.succ (max ℵ₀ κ₀)`
without any sharpness (`HasSharpCardinalBound`) hypothesis.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.ToposCompactPullbackClosure

noncomputable section

/-- In `spaces.{0}`, pullback closure of `τ`-compact objects holds at the successor regular
cardinal `Order.succ (max ℵ₀ κ₀)` above the threshold `κ₀`, with no sharpness hypothesis. -/
theorem spaces_pullbackClosedCompactObjects_at_successor :
    ∃ τ : Cardinal.{0}, τ.IsRegular ∧ Cardinal.aleph0 < τ ∧
      ∀ sq : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0}, IsPullbackSquare sq →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  obtain ⟨κ₀, hκ₀⟩ := isInfinityTopos_spaces.{0}.exists_pullbackClosedCompactObjects_threshold
  let τ : Cardinal.{0} := Order.succ (max Cardinal.aleph0.{0} κ₀)
  have hτ : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  exact ⟨τ, hτ, lt_of_le_of_lt (le_max_left _ _) (Order.lt_succ _),
    hκ₀ hτ (le_trans (le_max_right _ _) (Order.le_succ _))⟩

/-- In the arrow ∞-topos `Fun(Δ[1], spaces.{0})`, pullback closure of `τ`-compact objects holds
at every regular cardinal `τ ≥ κ₀`, and in particular at `Order.succ (max ℵ₀ κ₀)`. -/
theorem arrowSpaces_pullbackClosedCompactObjects_threshold :
    ∃ κ₀ : Cardinal.{0}, ∀ {τ : Cardinal.{0}}, τ.IsRegular → κ₀ ≤ τ →
      ∀ sq : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{1})).obj spaces.{0},
        IsPullbackSquare sq →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)) →
        IsKappaCompactObject.{1, 0, 0} τ
          (sq.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)) := by
  have hTop : IsInfinityTopos.{0, 1} ((ihom (Δ[1] : SSet.{1})).obj spaces.{0}) :=
    isInfinityTopos_functorSimplicialSet_of_small isInfinityTopos_spaces.{0}
  exact hTop.exists_pullbackClosedCompactObjects_threshold

end

end HigherToposTheory.Examples.ToposCompactPullbackClosure
