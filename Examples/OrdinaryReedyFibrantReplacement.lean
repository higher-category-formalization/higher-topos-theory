module

import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import HigherToposTheory.Chapter1.ReedyStructureData
import HigherToposTheory.Chapter4.OrdinaryReedyFibrantReplacement
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# A moving inverse Reedy diagram of simplicial sets

Replace the collapse of the standard 1-simplex to the terminal simplicial set.
The replacement is pointwise bifibrant and its arrow still identifies the images
of the two distinct vertices.
-/

open CategoryTheory Limits HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OrdinaryReedyFibrantReplacement

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

private noncomputable def intervalCollapse : Fin 2 ⥤ SSet.{0} :=
  ComposableArrows.mk₁ (terminal.from (Δ[1] : SSet.{0}))

private def step : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)

example :
    ∃ (G : Fin 2 ⥤ SSet.{0}) (i : intervalCollapse ⟶ G),
      (∀ j, IsCofibrant (G.obj j) ∧ IsFibrant (G.obj j)) ∧
      (∀ j, WeakEquivalence (i.app j)) ∧ ¬ Mono (G.map step) := by
  have hEndo : (ReedyCategory.ofWellFoundedGT (Fin 2)).HasTrivialEndomorphisms :=
    ⟨fun _ _ ↦ Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨G, i, hFib, hi⟩ :=
    ReedyCategory.exists_pointwiseFibrantReplacement hEndo intervalCollapse
  refine ⟨G, i, fun j ↦ ⟨?_, hFib j⟩, fun j ↦ (hi j).2, ?_⟩
  · have : IsCofibrant (intervalCollapse.obj j) :=
      (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    have : Cofibration (i.app j) := (hi j).1
    exact isCofibrant_of_cofibration (i.app j)
  · intro hMono
    have : Mono (i.app 0) := (SSet.modelCategoryQuillen.cofibration_iff _).1 (hi 0).1
    let v₀ : Δ[0] ⟶ intervalCollapse.obj 0 := SSet.stdSimplex.map (SimplexCategory.δ 0)
    let v₁ : Δ[0] ⟶ intervalCollapse.obj 0 := SSet.stdSimplex.map (SimplexCategory.δ 1)
    have h : v₀ ≫ intervalCollapse.map step = v₁ ≫ intervalCollapse.map step :=
      terminalIsTerminal.hom_ext _ _
    have h' : (v₀ ≫ i.app 0) ≫ G.map step = (v₁ ≫ i.app 0) ≫ G.map step := by
      simpa only [Category.assoc, i.naturality step] using
        congrArg (fun f ↦ f ≫ i.app 1) h
    have hEq : v₀ = v₁ := (cancel_mono (i.app 0)).1 ((cancel_mono (G.map step)).1 h')
    exact (by decide : (0 : Fin 2) ≠ 1)
      (SimplexCategory.δ_injective (SSet.stdSimplex.map_injective hEq))

end HigherToposTheory.Examples.OrdinaryReedyFibrantReplacement
