module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Grouping signed boundary terms by their surviving faces

Adapted from the fiber decomposition in `SimplicialSteenrodSquares.lean`
(based on windshower’s Wieland calculations), retaining integral signs.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {n k N : ℕ} (hN : n + n = N + k) {m : SimplexCategory}
  (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m)

/-- Group deletions in the overlap by the ordered pair of remaining faces. -/
theorem signed_fiber :
    (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
      if v ∈ I then signedA hN a β I v + signedB hN a β I v else 0) =
    ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then
          (if ((evenFaceSet I).erase v, oddFaceSet I) = EO then signedA hN a β I v else 0) +
          (if (evenFaceSet I, (oddFaceSet I).erase v) = EO then signedB hN a β I v else 0)
        else 0 := by
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v ∈ I <;> simp [hv, Finset.sum_add_distrib]

/-- A deletion in the overlap leaves two faces of the prescribed size
which still cover the simplex. All other fibers vanish. -/
theorem signed_fiber_bad (E O : Finset (Fin (N + 2)))
    (hbad : ¬ (E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ)) :
    (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
      if v ∈ I then
        (if ((evenFaceSet I).erase v, oddFaceSet I) = (E, O) then signedA hN a β I v else 0) +
        (if (evenFaceSet I, (oddFaceSet I).erase v) = (E, O) then signedB hN a β I v else 0)
      else 0) = 0 := by
  refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : v ∈ I
  · rw [ite_eq_left hv]
    refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add (0 : ℤ))
    · split_ifs with hp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        unfold signedA
        refine dite_eq_right fun h ↦ hbad ⟨?_, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem h.2, h.1.2]; omega
        · exact card_oddFaceSet_of_card_evenFaceSet (p := n + 1) (q := n)
            (k := k) (N := N + 1) (by omega) h.1.1 h.1.2
        · rw [Finset.erase_union_of_mem (subset_oddFaceSet I hv),
            evenFaceSet_union_oddFaceSet]
      · rfl
    · split_ifs with hp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
        unfold signedB
        refine dite_eq_right fun h ↦ hbad ⟨h.1.2, ?_, ?_⟩
        · have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n + 1)
            (k := k) (N := N + 1) (by omega) h.1.1 h.1.2
          rw [Finset.card_erase_of_mem h.2, hO]; omega
        · rw [Finset.union_erase_of_mem (subset_evenFaceSet I hv),
            evenFaceSet_union_oddFaceSet]
      · rfl
  · exact ite_eq_right hv

end HigherToposTheory.WielandTower
