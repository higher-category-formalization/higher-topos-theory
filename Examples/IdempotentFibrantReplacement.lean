module

import HigherToposTheory.Chapter1.IdempotentFibrantReplacement
import HigherToposTheory.Chapter1.KanModelStructure

/-! The idempotent of the simplicial interval collapsing it to its first vertex
extends to a nonidentity idempotent of a bifibrant simplicial set. -/

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.IdempotentFibrantReplacement

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private abbrev interval := (Δ[1] : SSet.{0})

private abbrev vertex (j : Fin 2) : (Δ[0] : SSet.{0}) ⟶ interval :=
  SSet.const (stdSimplex.obj₀Equiv.symm j)

private abbrev collapse : interval ⟶ interval :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

example :
    ∃ (Y : SSet.{0}) (i : interval ⟶ Y) (e' : Y ⟶ Y),
      IsFibrant Y ∧ IsCofibrant Y ∧ trivialCofibrations SSet.{0} i ∧
        e' ≫ e' = e' ∧ e' ≠ 𝟙 Y ∧
        vertex 0 ≫ i ≫ e' = vertex 0 ≫ i ∧ vertex 1 ≫ i ≫ e' = vertex 0 ≫ i := by
  obtain ⟨Y, i, e', hi, hY, hcof, he', hcomm⟩ :=
    exists_idempotent_fibrantReplacement collapse (SSet.comp_const _ _)
  have hX : IsCofibrant interval :=
    (SSet.modelCategoryQuillen.cofibration_iff (initial.to interval)).2 inferInstance
  have hvertex (j : Fin 2) : vertex j ≫ i ≫ e' = vertex 0 ≫ i := by
    rw [← hcomm, ← Category.assoc, SSet.comp_const]
  refine ⟨Y, i, e', hY, hcof hX, hi, he', ?_, hvertex 0, hvertex 1⟩
  intro h
  have hmono : Mono i := (SSet.modelCategoryQuillen.cofibration_iff i).1
    ((mem_trivialCofibrations_iff i).1 hi).1
  have hv : vertex 1 = vertex 0 :=
    (cancel_mono i).1 (by simpa only [h, Category.comp_id] using hvertex 1)
  have hv₀ := congrArg (fun f : (Δ[0] : SSet.{0}) ⟶ interval ↦
    f.app (Opposite.op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hv
  exact (by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective hv₀)

end

end HigherToposTheory.Examples.IdempotentFibrantReplacement
