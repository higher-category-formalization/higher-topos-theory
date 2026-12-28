module

public import HigherToposTheory.Chapter7.WielandTwoFormula

public section

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

set_option maxHeartbeats 4000000 in
/-- The seven faces of the degree-five correction sum to the two composites
when the triangle values satisfy the cocycle equation at vertex zero. -/
theorem two_polynomial (v : ℕ → ℕ → ℕ → ZMod 2)
    (hv : ∀ i j k : ℕ, 0 < i → i < j → j < k → k ≤ 6 →
      v i j k = v 0 j k + v 0 i k + v 0 i j) :
    (∑ d : Fin 7, twoCorrection (fun i j k =>
      v (i + if d.val ≤ i then 1 else 0) (j + if d.val ≤ j then 1 else 0)
        (k + if d.val ≤ k then 1 else 0))) = twoLeft v + twoRight v := by
  simp only [Fin.sum_univ_succ, twoCorrection, twoLeft, twoRight]
  norm_num
  simp (disch := decide) only [hv]
  have idem : ∀ x : ZMod 2, x ^ 2 = x := by decide
  have h12 := idem (v 0 1 2)
  have h13 := idem (v 0 1 3)
  have h14 := idem (v 0 1 4)
  have h15 := idem (v 0 1 5)
  have h16 := idem (v 0 1 6)
  have h23 := idem (v 0 2 3)
  have h24 := idem (v 0 2 4)
  have h25 := idem (v 0 2 5)
  have h26 := idem (v 0 2 6)
  have h34 := idem (v 0 3 4)
  have h35 := idem (v 0 3 5)
  have h36 := idem (v 0 3 6)
  have h45 := idem (v 0 4 5)
  have h46 := idem (v 0 4 6)
  have h56 := idem (v 0 5 6)
  grobner

end HigherToposTheory.WielandTower
