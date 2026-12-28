module

import HigherToposTheory.Chapter7.WielandSignInsideA
import HigherToposTheory.Chapter7.WielandSignInsideB
import HigherToposTheory.Chapter7.WielandSignedCut
public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Signed contributions over a valid pair of faces

Adapted from the fiber argument in windshower’s `SimplicialSteenrodSquares`.
The signed cut sum replaces the count modulo two.
-/

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- In a valid fiber, the signs of adjacent cuts cancel. Only the two
constant matching patterns can contribute to the signed differential. -/
public theorem signed_fiber_valid {n k N : ℕ} (hN : n + n = N + k) (hle : k ≤ n)
    {m : SimplexCategory} (a : (⦋n⦌ ⟶ m) → ℤ) (β : ⦋N + 1⦌ ⟶ m)
    (E O : Finset (Fin (N + 2)))
    (hEO : E.card = n + 1 ∧ O.card = n + 1 ∧ E ∪ O = Finset.univ) :
    (∑ I, ∑ v, if v ∈ I then
      (if ((evenFaceSet I).erase v, oddFaceSet I) = (E, O) then signedA hN a β I v else 0) +
      (if (evenFaceSet I, (oddFaceSet I).erase v) = (E, O) then signedB hN a β I v else 0)
      else 0) =
    ((if ∀ x ∈ Finset.univ \ (E ∩ O),
        decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O) = true then (1 : ℤ) else 0) -
     (if ∀ x ∈ Finset.univ \ (E ∩ O),
        decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O) = false then (1 : ℤ) else 0)) *
      ((-1 : ℤ) ^ (n - k) * faceSign E O *
        (a (faceOfFinset E hEO.1 ≫ β) * a (faceOfFinset O hEO.2.1 ≫ β))) := by
  have hcard : (E ∩ O).card = k := by
    have h := Finset.card_union_add_card_inter E O
    rw [hEO.2.2, Finset.card_univ, Fintype.card_fin, hEO.1, hEO.2.1] at h
    omega
  let S := Finset.univ \ (E ∩ O)
  let cuts := S.filter fun v ↦
    (∀ x ∈ S, x < v → isEvenMatch E O x = true) ∧
    (∀ x ∈ S, v < x → isEvenMatch E O x = false)
  -- Either deletion recovers the same overlap and hence the unique possible index.
  have support {I : Finset (Fin (N + 2))} {v : Fin (N + 2)} (hv : v ∈ I)
      (hp : ((evenFaceSet I).erase v, oddFaceSet I) = (E, O) ∨
        (evenFaceSet I, (oddFaceSet I).erase v) = (E, O)) :
      I = insert v (E ∩ O) ∧ v ∈ cuts := by
    simp only [Prod.mk.injEq] at hp
    have hi : E ∩ O = I.erase v := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [Finset.erase_inter, evenFaceSet_inter_oddFaceSet]
      · rw [Finset.inter_erase, evenFaceSet_inter_oddFaceSet]
    have hout : v ∉ E ∩ O := by rw [hi]; exact Finset.notMem_erase _ _
    have heq : I = insert v (E ∩ O) := by rw [hi, Finset.insert_erase hv]
    rw [heq] at hp
    exact ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hout⟩,
      (insert_reproduces_pair_iff hEO.2.2 hout).mp hp⟩⟩
  have hcut : (∑ v ∈ cuts, if isEvenMatch E O v then (1 : ℤ) else -1) =
      (if ∀ x ∈ S, isEvenMatch E O x = true then (1 : ℤ) else 0) -
      (if ∀ x ∈ S, isEvenMatch E O x = false then (1 : ℤ) else 0) := by
    convert signed_cut_sum S (isEvenMatch E O) using 1 <;> congr!
  erw [← hcut]
  rw [Finset.sum_mul, Finset.sum_comm,
    ← Finset.sum_subset (Finset.subset_univ cuts)]
  · refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hc := Finset.mem_filter.mp hv
    have hout := (Finset.mem_sdiff.mp hc.1).2
    let I := insert v (E ∩ O)
    have hvI : v ∈ I := Finset.mem_insert_self _ _
    have hk : I.card = k + 1 := by rw [Finset.card_insert_of_notMem hout, hcard]
    rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _)]
    · rw [ite_eq_left hvI]
      rcases (insert_reproduces_pair_iff hEO.2.2 hout).mpr hc.2 with ⟨he, ho⟩ | ⟨he, ho⟩
      · have hne : (evenFaceSet I, (oddFaceSet I).erase v) ≠ (E, O) := by
          intro h
          have heq : evenFaceSet I = E := congrArg Prod.fst h
          have hmem : v ∈ E := heq ▸ subset_evenFaceSet I hvI
          rw [← he] at hmem
          exact Finset.notMem_erase _ _ hmem
        have hecard : (evenFaceSet I).card = n + 2 := by
          have h := congrArg Finset.card he
          rw [Finset.card_erase_of_mem (subset_evenFaceSet I hvI), hEO.1] at h
          omega
        rw [ite_eq_left (Prod.ext he ho), ite_eq_right hne, add_zero, signedA,
          dite_eq_left ⟨⟨hk, hecard⟩, subset_evenFaceSet I hvI⟩]
        have hs := sign_inside_a hvI hk hecard hle
        dsimp only at hs
        conv_rhs at hs => rw [he, ho]
        rw [hs, mul_comm ((-1 : ℤ) ^ (n - k) * faceSign E O), mul_assoc]
        congr 3
        · congr 2; exact faceOfFinset_eq_of_eq _ _ he
        · congr 2; exact faceOfFinset_eq_of_eq _ _ ho
      · have hne : ((evenFaceSet I).erase v, oddFaceSet I) ≠ (E, O) := by
          intro h
          have heq : oddFaceSet I = O := congrArg Prod.snd h
          have hmem : v ∈ O := heq ▸ subset_oddFaceSet I hvI
          rw [← ho] at hmem
          exact Finset.notMem_erase _ _ hmem
        have hecard : (evenFaceSet I).card = n + 1 := by rw [he, hEO.1]
        rw [ite_eq_right hne, ite_eq_left (Prod.ext he ho), zero_add, signedB,
          dite_eq_left ⟨⟨hk, hecard⟩, subset_oddFaceSet I hvI⟩]
        have hs := sign_inside_b hvI hk hecard
        dsimp only at hs
        conv_rhs at hs => rw [he, ho]
        rw [hs, mul_comm ((-1 : ℤ) ^ (n - k) * faceSign E O), mul_assoc]
        congr 3
        · congr 2; exact faceOfFinset_eq_of_eq _ _ he
        · congr 2; exact faceOfFinset_eq_of_eq _ _ ho
    · intro J _ hne
      by_cases hj : v ∈ J
      · rw [ite_eq_left hj, ite_eq_right (fun h ↦ hne (support hj (.inl h)).1),
          ite_eq_right (fun h ↦ hne (support hj (.inr h)).1), add_zero]
      · exact ite_eq_right hj
  · intro v _ hv
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    by_cases hi : v ∈ I
    · rw [ite_eq_left hi, ite_eq_right (fun h ↦ hv (support hi (.inl h)).2),
        ite_eq_right (fun h ↦ hv (support hi (.inr h)).2), add_zero]
    · exact ite_eq_right hi

end HigherToposTheory.WielandTower
