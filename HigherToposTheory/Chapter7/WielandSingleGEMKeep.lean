module

public import HigherToposTheory.Chapter7.WielandGEMBasisData

/-!
# Selecting nonzero classes in the first Wieland product

For HTT Warning 7.2.2.31, the nonzero pointed classes span in each degree.
If at most one homogeneous class is nonzero, this choice retains at most
one coordinate of the first product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open GEMBasis JointTower StartTower

variable {Z : SSet.{0}} (z : Z _⦋0⦌)

/-- The nonzero pointed classes in degree `k`. -/
@[expose] def nonzero (k : ℕ) : Set (PointH z k) := {a | a ≠ 0}

/-- Omitting zero does not change the span in any degree. -/
theorem span_nonzero (k : ℕ) : Submodule.span (ZMod 2) (nonzero z k) = ⊤ := by
  change Submodule.span (ZMod 2) ({0}ᶜ : Set (PointH z k)) = ⊤
  rw [Set.compl_eq_univ_sdiff, Submodule.span_sdiff_singleton_zero, Submodule.span_univ]

/-- A retained coordinate is determined by its nonzero homogeneous class. -/
theorem single_keep (h : ∀ p q, ∀ a : PointH z p, ∀ b : PointH z q, a ≠ 0 → b ≠ 0 →
    (⟨p, a⟩ : Σ k, PointH z k) = ⟨q, b⟩) :
    Subsingleton (Subtype (keep (nonzero z))) := by
  let lift : (Σ k, PointH z k) → Σ k, (input z 0).grade k :=
    fun x => ⟨x.1, fun _ => x.2⟩
  constructor
  intro i j
  exact Subtype.ext (congrArg lift (h _ _ _ _ i.property j.property))

end HigherToposTheory.WielandTower.SingleGEM
