module

import HigherToposTheory

open CategoryTheory HigherToposTheory HomotopicalAlgebra SSet

universe u

example : List Lean.Name :=
  [``exists_contravariantKanSliceQuillenAdjunction, ``exists_contravariantKanSliceQuillenEquivalence]

-- A Book-root consumer can fill any ordinary horn against a printed
-- contravariant fibration over a Kan base, on the original total spaces.
example {S : SSet.{u}} [S.KanComplex] {X Y : Over S} (p : X ⟶ Y)
    (hp : contravariantHFibrations S p) {n : ℕ} (i : Fin (n + 2)) :
    HasLiftingProperty (horn (n + 1) i).ι p.left := by
  obtain ⟨M, _, _, _, hF, _, _, eqF, _, _⟩ := exists_contravariantKanSliceQuillenEquivalence S
  let := M
  have h : fibrations (Over S) p := hF.symm ▸ hp
  rw [eqF, kanQuillenSlice_fibrations] at h
  exact h _ (modelCategoryQuillen.horn_ι_mem_J _ _)
