module

import HigherToposTheory.Chapter3.CartesianCombinatorialModel
import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
import HigherToposTheory.Chapter4.CategoricalEquivalenceApplications

open CategoryTheory HomotopicalAlgebra SSet HigherToposTheory HigherToposTheory.MarkedSSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CartesianCombinatorialModel

noncomputable section

/-- The final vertex of the fully marked interval, as an object over the interval. -/
abbrev finalVertex : MarkedSSetOver (Δ[1] : SSet.{0}) := Over.mk (markedFinalVertex.{0} 1)

/-- The fully marked interval over itself. -/
abbrev interval : MarkedSSetOver (Δ[1] : SSet.{0}) := Over.mk (𝟙 (sharp.obj (Δ[1] : SSet.{0})))

/-- The inclusion of the final vertex into the fully marked interval, over the interval. -/
abbrev finalVertexInclusion : finalVertex ⟶ interval :=
  Over.homMk (markedFinalVertex.{0} 1) (Category.comp_id _)

-- The inclusion is not an isomorphism: the interval has two distinct vertices.
theorem not_isIso_finalVertexInclusion : ¬ IsIso finalVertexInclusion := by
  intro h
  have h₁ : IsIso ((forget ⋙ (evaluation _ _).obj (Opposite.op ⦋0⦌)).map
      ((Over.forget _).map finalVertexInclusion)) := inferInstance
  have hinj := ((isIso_iff_bijective _).1 h₁).2
  obtain ⟨a, ha⟩ := hinj (stdSimplex.obj₀Equiv.symm 0)
  obtain ⟨b, hb⟩ := hinj (stdSimplex.obj₀Equiv.symm 1)
  have hab : a = b :=
    stdSimplex.ext (n := 0) (d := 0) a b (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  subst hab
  have := ha.symm.trans hb
  exact absurd (stdSimplex.obj₀Equiv.symm.injective this) (by decide)

-- In the Cartesian model structure over the interval, the final vertex inclusion is a
-- trivial cofibration that is not an isomorphism, and the structure is combinatorial.
example : ∃ M : ModelCategory (MarkedSSetOver (Δ[1] : SSet.{0})), letI := M
    IsCombinatorialModelCategory.{0} (MarkedSSetOver (Δ[1] : SSet.{0})) ∧
      HomotopicalAlgebra.cofibrations _ finalVertexInclusion ∧
      weakEquivalences _ finalVertexInclusion ∧ ¬ IsIso finalVertexInclusion := by
  obtain ⟨M, -, hComb, hC, hW, -, -⟩ := exists_leftProper_combinatorialCartesianModelCategory
    (Δ[1] : SSet.{0})
  refine ⟨M, hComb, ?_, ?_, not_isIso_finalVertexInclusion⟩
  · rw [hC]
    change MarkedSSet.cofibrations (markedFinalVertex.{0} 1)
    rw [cofibrations_iff]
    rw [NatTrans.mono_iff_mono_app]
    intro n
    induction n using Opposite.rec with | op n
    rw [mono_iff_injective]
    intro x y _
    exact stdSimplex.ext (n := 0) (d := n.len) x y (fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)
  · rw [hW]
    exact isCartesianEquivalence_of_markedAnodyne _ (markedAnodyne_markedFinalVertex 1)

end

end HigherToposTheory.Examples.CartesianCombinatorialModel
