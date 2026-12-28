module

public import HigherToposTheory.Chapter7.WielandGridNormalRight
public import HigherToposTheory.Chapter7.WielandGridNormalFixed
public import HigherToposTheory.Chapter7.WielandGridCycleData

/-! # Normalization of shuffle evaluation in the second variable -/

public section

open CategoryTheory Opposite SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.GridNormal

open GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- Fixing the first simplex gives a normalized cochain on the second factor. -/
@[expose] def in_second (a : Grid p q) (c : NC (X ⊗ Y) (p + q)) (u : X _⦋p⦌) : NC Y q := by
  refine ⟨fun v => c.val (shuffle (p := p) (q := q) u v a), ?_⟩
  intro k v α h
  obtain ⟨θ, ht, hl, hr⟩ := collapse_right a α h
  simpa only [shuffle, op_comp, Functor.map_comp_apply] using
    eval_zero c u v (left a) (right a ≫ α) θ ht hl hr

theorem in_second_apply (a : Grid p q) (c : NC (X ⊗ Y) (p + q)) (u : X _⦋p⦌)
    (v : Y _⦋q⦌) :
    (in_second a c u).val v = c.val (shuffle (p := p) (q := q) u v a) := rfl

end HigherToposTheory.WielandTower.GridNormal
