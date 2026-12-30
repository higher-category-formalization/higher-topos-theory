module

import HigherToposTheory.Chapter1.IntervalEndomorphisms

/-!
Narrow-import regressions for the maps between `Δ[0]` and `Δ[1]`. Run with
`lake env lean -DwarningAsError=true tests/IntervalEndomorphismsImports.lean` after building the
Book.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``stdSimplex_δ_zero_ne_δ_one,
  ``stdSimplex_one_edge_eq_id_or_const]

-- The cases of `stdSimplex_one_edge_eq_id_or_const` are distinct: the identity is not constant,
-- and the two constant maps differ.
example : ∀ i : Fin 2,
    (𝟙 _ : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≠ SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) := by
  decide

example : (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) ≠
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  decide
