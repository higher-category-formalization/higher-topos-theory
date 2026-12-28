module

public import HigherToposTheory.Chapter7.WielandGridNormalLeft
public import HigherToposTheory.Chapter7.WielandGridNormalFixed
public import HigherToposTheory.Chapter7.WielandGridCycleData

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridNormal

open GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Fixing the second simplex in a shuffle gives a normalized cochain on the first factor. -/
@[expose] def in_first (a : Grid p q) (c : NC (X ⊗ Y) (p + q)) (v : Y _⦋q⦌) : NC X p := by
  refine ⟨fun u ↦ c.val (shuffle (p := p) (q := q) u v a), ?_⟩
  intro k x α hα
  obtain ⟨θ, ht, hl, hr⟩ := collapse_left a α hα
  simpa only [shuffle, op_comp, X.map_comp, ConcreteCategory.comp_apply] using
    eval_zero c x v (left a ≫ α) (right a) θ ht hl hr

theorem in_first_apply (a : Grid p q) (c : NC (X ⊗ Y) (p + q)) (v : Y _⦋q⦌) (u : X _⦋p⦌) :
    (in_first a c v).val u = c.val (shuffle (p := p) (q := q) u v a) := rfl

end HigherToposTheory.WielandTower.GridNormal
