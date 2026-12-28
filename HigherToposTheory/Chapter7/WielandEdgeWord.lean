module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Prescribed consecutive edges in K(ℤ/2, 1)

For the mixed tests in HTT Warning 7.2.2.31, label each vertex by the sum
of the preceding letters. The coboundary recovers each letter on its edge.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The simplex whose consecutive edges spell the binary word `a`. -/
def edgeWord {k : ℕ} (a : Fin k → ZMod 2) : (EM 1) _⦋k⦌ :=
  (coboundaryToCocycles (ZMod 2) 0).app _
    ⟨fun θ ↦ Fin.partialSum a (θ.toOrderHom 0), by
      intro θ hθ
      exact (hθ (SimplexCategory.mono_iff_injective.2
        (fun x y _ ↦ Subsingleton.elim (α := Fin 1) x y))).elim⟩

/-- Consecutive prefix sums differ by the intervening letter. -/
theorem edgeWord_edge {k : ℕ} (a : Fin k → ZMod 2) (i : Fin k) :
    (edgeWord a).1.1 (SimplexCategory.mkOfSucc i) = a i := by
  change cobdry (fun θ : ⦋0⦌ ⟶ ⦋k⦌ ↦ Fin.partialSum a (θ.toOrderHom 0))
    (SimplexCategory.mkOfSucc i) = a i
  unfold cobdry
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  change Fin.partialSum a i.succ + -Fin.partialSum a i.castSucc = a i
  rw [Fin.partialSum_succ, add_comm, neg_add_cancel_left]

end HigherToposTheory.WielandTower
