module

public import HigherToposTheory.Chapter7.WielandCycleProductFirst
public import HigherToposTheory.Chapter7.WielandCycleProductSecond
public import HigherToposTheory.Chapter7.WielandCycleProductLinear
import HigherToposTheory.Chapter7.WielandGridBoundaryApplication
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation

/-!
# Products of finite mod-two cycles

A coboundary on the product evaluates as the sum of the contributions of
the two boundaries. Normalization lets each contribution be tested against
the original cycle on one factor.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower.CycleProduct

open SimplicialEilenbergMacLane GridPath GridCycle

variable {X Y : SSet.{0}} {p q : ℕ}

/-- The shuffle product of two finite cycles annihilates every coboundary. -/
theorem closed_product (s : Finset (X _⦋p + 1⦌)) (t : Finset (Y _⦋q + 1⦌))
    (hs : Closed s) (ht : Closed t) (c : X ⊗ Y ⟶ cochains (ZMod 2) (p + 1 + q)) :
    total (p := p+1) (q := q+1) s t (c ≫ coboundaryToCocycles _ _) = 0 := by
  let d := ncEquiv (X ⊗ Y) (p + 1 + q) c
  obtain ⟨w, hw⟩ := GridBoundary.extend d
  obtain ⟨e, he⟩ := GridBoundary.transport (m := p + (q + 1)) (by omega) w d hw
  have split (u : X _⦋p + 1⦌) (v : Y _⦋q + 1⦌) :
      (∑ a : Grid (p+1) (q+1), emEval (c ≫ coboundaryToCocycles _ _)
        (shuffle (p := p+1) (q := q+1) u v a)) =
      (∑ i : Fin (p+2), ∑ a : Grid p (q+1),
        e.val (shuffle (p := p) (q := q+1) (X.δ i u) v a)) +
      ∑ i : Fin (q+2), ∑ a : Grid (p+1) q,
        d.val (shuffle (p := p+1) (q := q) u (Y.δ i v) a) := by
    have h := GridBoundary.formula (p := p) (q := q) w u v
    simp only [GridBoundary.read, hw, he] at h
    simp only [boundary_evaluation]
    exact h
  simp only [total, split, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := s) (t := t)]
  simp only [first_zero (p := p) (q := q+1) s hs, second_zero (p := p+1) (q := q) t ht,
    Finset.sum_const_zero, add_zero]

/-- The shuffle product of two cycles gives a functional on pointed cohomology. -/
theorem detector (s : Finset (X _⦋p + 1⦌)) (t : Finset (Y _⦋q + 1⦌))
    (hs : Closed s) (ht : Closed t) (w : (X ⊗ Y) _⦋0⦌) :
    ∃ L : PointH w (p+1+(q+1)) →ₗ[ZMod 2] ZMod 2,
      ∀ (f : X ⊗ Y ⟶ EM (p+1+(q+1))) (hf : f.app _ w = zeroVertex (ZMod 2) _),
        L (pointRep w f hf) = total (p := p+1) (q := q+1) s t f :=
  exists_total_linear s t w (closed_product s t hs ht)

end HigherToposTheory.WielandTower.CycleProduct
