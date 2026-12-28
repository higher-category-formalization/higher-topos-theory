module

import HigherToposTheory.Chapter7.WielandTwoFormula

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The characteristic cochain of the edges 02 and 35 of the standard six-simplex. -/
private def edges (α : ⦋1⦌ ⟶ ⦋6⦌) : ZMod 2 :=
  if (α.toOrderHom 0, α.toOrderHom 1) ∈ ([(0, 2), (3, 5)] : List (Fin 7 × Fin 7))
    then 1 else 0

private lemma edges_normalized : IsNormalized (ZMod 2) edges := by
  intro α hα
  rw [SimplexCategory.mono_iff_injective] at hα
  obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α hα
  have diag (x : Fin 7) : (x, x) ∉ ([(0, 2), (3, 5)] : List (Fin 7 × Fin 7)) := by
    simp
    omega
  unfold edges
  apply ite_eq_right
  fin_cases i
  exact diag (β.toOrderHom 0)

-- Only the product on 023, 012, 356 and 345 survives, on the right.
private theorem boundary_values :
    twoLeft (triVal (cobdry edges) (𝟙 ⦋6⦌)) = 0 ∧
    twoRight (triVal (cobdry edges) (𝟙 ⦋6⦌)) = 1 := by
  decide

example : ∃ c : (⦋2⦌ ⟶ ⦋6⦌) → ZMod 2, IsNormalized (ZMod 2) c ∧ cobdry c = 0 ∧
    twoLeft (triVal c (𝟙 ⦋6⦌)) ≠ twoRight (triVal c (𝟙 ⦋6⦌)) :=
  ⟨cobdry edges, isNormalized_cobdry edges_normalized, cobdry_cobdry edges, by
    rw [boundary_values.1, boundary_values.2]
    exact zero_ne_one⟩

end HigherToposTheory.WielandTower
