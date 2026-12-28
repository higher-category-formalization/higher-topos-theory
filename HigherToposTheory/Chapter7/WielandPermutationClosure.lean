module

public import HigherToposTheory.Chapter7.WielandPermutationQuad
public import HigherToposTheory.Chapter7.WielandPermutationMiddle

/-!
# Permuting four tensor factors

The two outer adjacent swaps act within the paired factors. The middle
swap crosses the pairing. Together they realize every permutation, with
the inverse permutation indexing the inputs of the resulting tensor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

open Exchange Swap

/-- Every permutation is realized by a chain map on the paired fourfold tensor. -/
theorem realizes (X : Target) (g : Exchange.S) : ∃ f : Four X ⟶ Four X, Does g f := by
  have hg : g ∈ Submonoid.closure (Set.range fun i : Fin 3 => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  induction hg using Submonoid.closure_induction with
  | one => exact ⟨𝟙 _, fun _ => rfl⟩
  | mul g h _ _ hg hh =>
    obtain ⟨u, hu⟩ := hg
    obtain ⟨v, hv⟩ := hh
    exact ⟨v ≫ u, compose hu hv⟩
  | mem g h =>
    obtain ⟨i, rfl⟩ := h
    fin_cases i
    · refine ⟨braid X X ⊗ₘ 𝟙 _, fun x => ?_⟩
      unfold quad
      rw [mapPair, flipPair, pushId]
      rfl
    · exact ⟨middle X, fun x => middlePair (x 0) (x 1) (x 2) (x 3)⟩
    · refine ⟨𝟙 _ ⊗ₘ braid X X, fun x => ?_⟩
      unfold quad
      rw [mapPair, flipPair, pushId]
      rfl

/-- A chain map realizing the permutation of the four tensor factors. -/
noncomputable def perm (X : Target) (g : Exchange.S) : Four X ⟶ Four X :=
  (realizes X g).choose

/-- The output in slot `i` comes from the input in slot `g⁻¹ i`. -/
theorem spec {X : Target} (g : Exchange.S) (x : Fin 4 → Elem X) :
    push (perm X g) (quad x) = quad (fun i => x (g⁻¹ i)) :=
  (realizes X g).choose_spec x

end HigherToposTheory.WielandTower.FourOp.Permutation
