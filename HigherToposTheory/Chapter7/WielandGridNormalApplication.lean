module

public import HigherToposTheory.Chapter7.WielandGridNormalFirst
public import HigherToposTheory.Chapter7.WielandGridNormalSecond
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Partial evaluation of a normalized cochain on a shuffle sum

Fixing a simplex of either factor leaves a normalized cochain on the other
factor. This lets a cycle in that factor annihilate the corresponding
part of the shuffle boundary.
-/

public section

open CategoryTheory Simplicial SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.GridNormal

open GridPath GridCycle SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Fixing the second input gives a cochain on the first factor. -/
theorem first_sum (c : NC (X ⊗ Y) (p + q)) (v : Y _⦋q⦌) :
    ∃ d : X ⟶ cochains (ZMod 2) p, ∀ u : X _⦋p⦌,
      (d.app _ u).val (𝟙 _) =
        ∑ a : Grid p q, c.val (shuffle (p := p) (q := q) u v a) := by
  let d : NC X p := ⟨fun u => ∑ a : Grid p q, (in_first a c v).val u,
    fun k y α h => Finset.sum_eq_zero fun a _ => (in_first a c v).property k y α h⟩
  refine ⟨(ncEquiv X p).symm d, fun u => ?_⟩
  rw [← ncEquiv_apply, Equiv.apply_symm_apply]
  rfl

/-- Fixing the first input gives a cochain on the second factor. -/
theorem second_sum (c : NC (X ⊗ Y) (p + q)) (u : X _⦋p⦌) :
    ∃ d : Y ⟶ cochains (ZMod 2) q, ∀ v : Y _⦋q⦌,
      (d.app _ v).val (𝟙 _) =
        ∑ a : Grid p q, c.val (shuffle (p := p) (q := q) u v a) := by
  let d : NC Y q := ⟨fun v => ∑ a : Grid p q, (in_second a c u).val v,
    fun k y α h => Finset.sum_eq_zero fun a _ => (in_second a c u).property k y α h⟩
  refine ⟨(ncEquiv Y q).symm d, fun v => ?_⟩
  rw [← ncEquiv_apply, Equiv.apply_symm_apply]
  rfl

end HigherToposTheory.WielandTower.GridNormal
