module

public import HigherToposTheory.Chapter7.SimplicialSteenrodSquares
public import HigherToposTheory.Chapter7.WielandParity
import HigherToposTheory.Chapter7.WielandErase
import HigherToposTheory.Chapter7.WielandOmitFaces
import HigherToposTheory.Chapter7.WielandReindex

public section

open CategoryTheory HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- On an arbitrary cochain, the first square pairs faces whose omitted
vertices have the same parity. The two possible orders in the cup product
give the same contribution by commutativity. -/
theorem sqOne_faces (n : ℕ) {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (β : ⦋n + 1⦌ ⟶ m) :
    steenrodSqFun 1 n c β = sameParityPairs (fun i => c (SimplexCategory.δ i ≫ β)) := by
  cases n with
  | zero =>
    rw [sameParityPairs_two]
    rfl
  | succ n =>
    rw [steenrodSqFun, dite_eq_left (show 1 ≤ n + 1 by omega), sameParityPairs]
    unfold cupKFun
    refine (sum_omitTwo (n := n + 1) _ ?_).trans ?_
    · intro s hs
      exact dite_eq_right fun h => hs h.1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k hk => ?_
    have hjk := (Finset.mem_filter.mp hk).2
    by_cases hp : j.val % 2 = k.val % 2
    · rw [ite_eq_left hp]
      have card {j : Fin (n + 1 + 2)} {s : Finset (Fin (n + 1 + 2))}
          (h : s = Finset.univ.erase j) : s.card = n + 1 + 1 := by
        rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]
        rfl
      rcases omitTwo_faces hjk hp with ⟨he, ho⟩ | ⟨he, ho⟩
      · rw [dite_eq_left ⟨omitTwo_card hjk, card he⟩,
          faceOfFinset_eq_delta _ j he, faceOfFinset_eq_delta _ k ho]
      · rw [dite_eq_left ⟨omitTwo_card hjk, card he⟩,
          faceOfFinset_eq_delta _ k he, faceOfFinset_eq_delta _ j ho, mul_comm]
    · rw [ite_eq_right hp, dite_eq_right fun h => omitTwo_bad hjk hp h.2]

end HigherToposTheory.WielandTower
