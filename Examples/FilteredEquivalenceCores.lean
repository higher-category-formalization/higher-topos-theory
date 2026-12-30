module

import HigherToposTheory.Chapter5.FilteredEquivalenceCores
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.CodiscreteCategory
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! The directed edge of the walking arrow first has an inverse in the codiscrete second stage.
The supplied witnesses there are the chains `1 → 0`, `0 → 1 → 0` and `1 → 0 → 1`. -/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.FilteredEquivalenceCores

noncomputable section

private abbrev V := Codiscrete (Fin 2)
private abbrev zeroV : V := ⟨0⟩
private abbrev oneV : V := ⟨1⟩
private abbrev u : zeroV ⟶ oneV := (Codiscrete.iso zeroV oneV).hom
private abbrev v : oneV ⟶ zeroV := (Codiscrete.iso zeroV oneV).inv
private abbrev step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
private abbrev initial := nerve.edgeMk step
private abbrev forward : nerve (Fin 2) ⟶ nerve V := nerveMap (Codiscrete.functor (id : Fin 2 → Fin 2))
private abbrev stage : Fin 2 ⥤ SSet.{0} := ComposableArrows.mk₁ forward
private abbrev c := coconeOfDiagramTerminal (Fin.isTerminalLast 1) stage

private def supplied : (nerve.edgeMk u).InvStruct where
  inv := nerve.edgeMk v
  homInvId :=
    { simplex := ComposableArrows.mk₂ u v
      d₂ := ComposableArrows.ext₁ rfl rfl rfl
      d₀ := ComposableArrows.ext₁ rfl rfl rfl
      d₁ := ComposableArrows.ext₁ rfl rfl rfl }
  invHomId :=
    { simplex := ComposableArrows.mk₂ v u
      d₂ := ComposableArrows.ext₁ rfl rfl rfl
      d₀ := ComposableArrows.ext₁ rfl rfl rfl
      d₁ := ComposableArrows.ext₁ rfl rfl rfl }

private theorem not_invertible_at_zero : ¬ Nonempty initial.InvStruct := by
  rintro ⟨I⟩
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv I.inv))

private theorem initial_image : (c.ι.app 0).app (op ⦋1⦌) initial.edge = (nerve.edgeMk u).edge := by
  change (stage.map ((Fin.isTerminalLast 1).from 0)).app _ initial.edge = _
  rw [show (Fin.isTerminalLast 1).from 0 = step from Subsingleton.elim _ _]
  exact ComposableArrows.ext₁ rfl rfl rfl

-- A witness supplied at the colimit must be recovered at the second stage, with both
-- ordered triangles intact. The negative case rules out a vacuous identity transition.
example : ∃ (j : Fin 2) (f : 0 ⟶ j)
    (t : (Edge.mk' ((stage.map f).app (op ⦋1⦌) initial.edge)).InvStruct),
    j = 1 ∧ (c.ι.app j).app _ t.inv.edge = ComposableArrows.mk₁ v ∧
      (c.ι.app j).app _ t.homInvId.simplex = ComposableArrows.mk₂ u v ∧
      (c.ι.app j).app _ t.invHomId.simplex = ComposableArrows.mk₂ v u := by
  obtain ⟨j, f, t, hi, h₀, h₁⟩ := exists_stage_with_specified_inverse
    (colimitOfDiagramTerminal (Fin.isTerminalLast 1) stage) 0 initial.edge
    (supplied.ofEq initial_image.symm)
  refine ⟨j, f, t, ?_, hi, h₀, h₁⟩
  fin_cases j
  · exfalso
    have hf : f = 𝟙 0 := Subsingleton.elim _ _
    exact not_invertible_at_zero ⟨t.ofEq (by rw [hf, stage.map_id]; rfl)⟩
  · rfl

end

end HigherToposTheory.Examples.FilteredEquivalenceCores
