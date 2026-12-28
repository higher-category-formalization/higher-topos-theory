module

public import HigherToposTheory.Chapter7.WielandFiniteGEMFinite

/-!
# Nonzero coordinates for the degree-zero kernel test

For HTT Warning 7.2.2.31, selecting all nonzero pointed classes gives a
spanning family. When positive degrees vanish and degree zero is finite,
this family selects a finite product of degree-zero factors.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open FiniteGEM GEMBasis

variable {Z : SSet.{0}}

/-- A retained nonzero class cannot lie in a positive degree. -/
theorem supported (z : Z _⦋0⦌) (ho : ∀ k, 0 < k → Subsingleton (PointH z k)) :
    ∀ i, deg (fun k => ({a | a ≠ 0} : Set (PointH z k))) i = 0 := by
  intro i
  exact Nat.eq_zero_of_not_pos fun h => i.property ((ho i.val.1 h).elim _ _)

/-- Finiteness in degree zero suffices to bound the entire selected family. -/
theorem finite_support (z : Z _⦋0⦌) [Finite (PointH z 0)]
    (ho : ∀ k, 0 < k → Subsingleton (PointH z k)) :
    Finite (Subtype (keep (fun k => ({a | a ≠ 0} : Set (PointH z k))))) := by
  refine finite_keep _ (fun _ h => h rfl) ?_ 0 ho
  rintro (_ | k)
  · infer_instance
  · have := ho _ (Nat.succ_pos k)
    infer_instance

/-- Discarding the zero class preserves the span in every degree. -/
theorem span_support (z : Z _⦋0⦌) (k : ℕ) :
    Submodule.span (ZMod 2) ({a | a ≠ 0} : Set (PointH z k)) = ⊤ := by
  rw [show ({a | a ≠ 0} : Set (PointH z k)) = Set.univ \ {0} by ext; simp,
    Submodule.span_sdiff_singleton_zero, Submodule.span_univ]

end HigherToposTheory.WielandTower.VertexMix
