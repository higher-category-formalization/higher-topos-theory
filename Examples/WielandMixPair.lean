module

import HigherToposTheory.Chapter7.WielandMixPair
import HigherToposTheory.Chapter7.WielandTwoOne
import HigherToposTheory.Chapter7.WielandTwoTop

/-!
# A mixed pair whose sum is a nonzero coboundary

On the standard 8-simplex take the coboundary of the characteristic cochain
of edges 02, 35 and 57. On the face omitting 8 only Sq¹ ∪ Sq² survives.
On the face omitting 4 only Sq² ∪ Sq¹ survives.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

private def edges (α : ⦋1⦌ ⟶ ⦋8⦌) : ZMod 2 :=
  if (α.toOrderHom 0, α.toOrderHom 1) ∈ ([(0, 2), (3, 5), (5, 7)] :
      List (Fin 9 × Fin 9)) then 1 else 0

private lemma edges_normalized : IsNormalized (ZMod 2) edges := by
  intro α hα
  rw [SimplexCategory.mono_iff_injective] at hα
  obtain ⟨i, β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective α hα
  have diag (x : Fin 9) : (x, x) ∉ ([(0, 2), (3, 5), (5, 7)] :
      List (Fin 9 × Fin 9)) := by decide +revert
  unfold edges
  apply ite_eq_right
  fin_cases i
  exact diag (β.toOrderHom 0)

private noncomputable def input : (EM 2) _⦋8⦌ :=
  ⟨⟨cobdry edges, isNormalized_cobdry edges_normalized⟩, cobdry_cobdry _⟩

private noncomputable def forward :=
  cupKFun (p := 3) (q := 4) (N := 7) (k := 0) rfl
    (steenrodSqFun 1 2 input.1.1) (steenrodSqFun 2 2 input.1.1)

private noncomputable def backward :=
  cupKFun (p := 4) (q := 3) (N := 7) (k := 0) rfl
    (steenrodSqFun 2 2 input.1.1) (steenrodSqFun 1 2 input.1.1)

private lemma face_values :
    forward (SimplexCategory.δ 8) = 1 ∧ backward (SimplexCategory.δ 8) = 0 ∧
    forward (SimplexCategory.δ 4) = 0 ∧ backward (SimplexCategory.δ 4) = 1 := by
  simp only [forward, backward, cupKFun_zero_eq_awCup, one_two, top_two]
  decide

private def pair : MixPair 2 6 := ⟨1, 2, 0, rfl⟩

example : mixPairValue pair input.1.1 ≠ 0 ∧
    cobdry ((mixPairCorrection (𝟙 (EM 2)) pair).app _ input).1 =
      mixPairValue pair input.1.1 := by
  refine ⟨?_, mixPairCorrection_cobdry (𝟙 (EM 2)) pair input⟩
  intro h
  have he := congrFun h (SimplexCategory.δ 8)
  change forward (SimplexCategory.δ 8) + backward (SimplexCategory.δ 8) = 0 at he
  rw [face_values.1, face_values.2.1, add_zero] at he
  exact one_ne_zero he

end HigherToposTheory.WielandTower
