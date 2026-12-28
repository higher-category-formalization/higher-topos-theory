module

public import HigherToposTheory.Chapter7.WielandGEMBasisData

/-!
# Finiteness of the selected Wieland coordinates

For HTT Warning 7.2.2.31, a family of nonzero classes in bounded,
degreewise finite pointed cohomology selects a finite product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis SeedKernel JointTower StartTower

/-- Retained coordinates are determined by a degree at most `d` and a class in that degree. -/
theorem finite_keep {Z : SSet.{0}} {z : Z _⦋0⦌} (S : ∀ k, Set (PointH z k))
    (hz : ∀ k, (0 : PointH z k) ∉ S k) (hf : ∀ k, Finite (PointH z k))
    (d : ℕ) (hd : ∀ k, d < k → Subsingleton (PointH z k)) :
    Finite (Subtype (keep S)) := by
  have bound (i : Subtype (keep S)) : i.val.1 ≤ d := by
    by_contra! h
    have eq : (0 : PointH z i.val.1) = i.val.2 (Nat.zero_le _) :=
      (hd i.val.1 h).elim _ _
    apply hz i.val.1
    rw [eq]
    exact i.property
  let encode : Subtype (keep S) → Σ k : Fin (d + 1), PointH z k.val :=
    fun i => ⟨⟨i.val.1, Nat.lt_succ_of_le (bound i)⟩, i.val.2 (Nat.zero_le _)⟩
  let decode : (Σ k : Fin (d + 1), PointH z k.val) → Σ k, (input z 0).grade k :=
    fun p => ⟨p.1.val, fun _ => p.2⟩
  have recover (i : Subtype (keep S)) : decode (encode i) = i.val := by
    exact congrArg (Sigma.mk i.val.1) (funext fun _ => rfl)
  refine Finite.of_injective encode fun i j hij => Subtype.ext ?_
  exact (recover i).symm.trans ((congrArg decode hij).trans (recover j))

end HigherToposTheory.WielandTower.FiniteGEM
