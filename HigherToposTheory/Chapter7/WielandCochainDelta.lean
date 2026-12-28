module

public import HigherToposTheory.Chapter7.WielandNormalizedCochain
import HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# The normalized mod-two coboundary for the Wieland tower

For the relative homotopy comparison supporting HTT Warning 7.2.2.31, we transport the
simplicial coboundary to normalized functions on simplices. This keeps the cocycle
condition compatible with the Eilenberg–MacLane model in every degree.
-/

@[expose] public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- The normalized coboundary obtained by postcomposition with the simplicial coboundary. -/
def ncDelta {X : SSet.{0}} {m : ℕ} (φ : NC X m) : NC X (m + 1) :=
  ncEquiv X (m + 1) ((ncEquiv X m).symm φ ≫ coboundary (ZMod 2) m)

/-- Normalized mod-two cocycles on a simplicial set. -/
def NCycle (X : SSet.{0}) (m : ℕ) := {φ : NC X m // ∀ x, (ncDelta φ).val x = 0}

/-- In characteristic two the coboundary sums the values on all faces without signs. -/
lemma ncDelta_apply {X : SSet.{0}} {m : ℕ} (φ : NC X m) (x : X _⦋m + 1⦌) :
    (ncDelta φ).val x = ∑ i : Fin (m + 2), φ.val (X.δ i x) := by
  change cobdry (fun α : ⦋m⦌ ⟶ ⦋m + 1⦌ ↦ φ.val (X.map α.op x)) (𝟙 _) = _
  rw [SimplicialSteenrod.cobdry_zmod2_apply]
  simp only [Category.comp_id]
  rfl

end HigherToposTheory.WielandTower
