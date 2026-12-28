module

public import HigherToposTheory.Chapter7.WielandSignedFiber
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Interior terms of the signed self-product differential

Group overlap deletions by the surviving pair of faces. The two endpoint
conditions contribute with opposite signs, even when both hold.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

variable {n k N : ℕ} (hN : n + n = N + (k + 1)) (hle : k + 1 ≤ n)
  {m : SimplexCategory} (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m)

variable (bad : ∀ E O : Finset (Fin (N + 2)),
  ¬(E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ) →
  (∑ I, ∑ v, if v ∈ I then
    (if ((evenFaceSet I).erase v, oddFaceSet I) = (E, O) then signedA hN a β I v else 0) +
    (if (evenFaceSet I, (oddFaceSet I).erase v) = (E, O) then signedB hN a β I v else 0)
    else 0) = 0)
variable (valid : ∀ E O : Finset (Fin (N + 2)),
  ∀ h : E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ,
  (∑ I, ∑ v, if v ∈ I then
    (if ((evenFaceSet I).erase v, oddFaceSet I) = (E, O) then signedA hN a β I v else 0) +
    (if (evenFaceSet I, (oddFaceSet I).erase v) = (E, O) then signedB hN a β I v else 0)
    else 0) =
  ((if ∀ x ∈ Finset.univ \ (E ∩ O),
      decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O) = true then (1 : ℤ) else 0) -
   (if ∀ x ∈ Finset.univ \ (E ∩ O),
      decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O) = false then (1 : ℤ) else 0)) *
    ((-1 : ℤ) ^ (n - (k + 1)) * faceSign E O *
      (a (faceOfFinset E h.1 ≫ β) * a (faceOfFinset O h.2.1 ≫ β))))

include bad valid in
/-- The overlap deletions give the difference of the two parity sums. -/
theorem signed_interior_of_fibers :
    (∑ I, ∑ v, if v ∈ I then signedA hN a β I v + signedB hN a β I v else 0) =
    (-1 : ℤ) ^ (n - (k + 1)) *
      ((∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        if hEO : (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
            (∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2),
              decide (if Even (rankBefore (EO.1 ∩ EO.2) x) then x ∈ EO.1 else x ∈ EO.2) = true)
        then faceSign EO.1 EO.2 *
          (a (faceOfFinset EO.1 hEO.1.1 ≫ β) * a (faceOfFinset EO.2 hEO.1.2.1 ≫ β))
        else 0) -
       (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        if hEO : (EO.1.card = n + 1 ∧ EO.2.card = n + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
            (∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2),
              decide (if Even (rankBefore (EO.1 ∩ EO.2) x) then x ∈ EO.1 else x ∈ EO.2) = false)
        then faceSign EO.1 EO.2 *
          (a (faceOfFinset EO.1 hEO.1.1 ≫ β) * a (faceOfFinset EO.2 hEO.1.2.1 ≫ β))
        else 0)) := by
  rw [signed_fiber, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  rintro ⟨E, O⟩ _
  by_cases h : E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ
  · rw [valid E O h]
    simp only [h, true_and, sub_mul, mul_sub, mul_assoc]
    congr 1 <;> split_ifs <;> simp_all only [one_mul, zero_mul, mul_zero]
  · rw [bad E O h]
    simp only [h, false_and, ↓reduceDIte, sub_self, mul_zero]

end HigherToposTheory.WielandTower
