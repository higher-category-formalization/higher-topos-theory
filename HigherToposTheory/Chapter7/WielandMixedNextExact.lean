module

public import HigherToposTheory.Chapter7.WielandMixedNextFormula
public import HigherToposTheory.Chapter7.WielandMixedNextNormalize
public import HigherToposTheory.Chapter7.WielandMixedNextRealize
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedCochain

/-!
# Exactness one degree above the bottom mixed degree

The adjacent degeneracies give a normalized primitive. Its face sum recovers
the original cochain on every simplex of the product.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.MixedNext

open SimplicialEilenbergMacLane

/-- A closed mod-two cochain in degree `k + 3` vanishing on both axes is exact
if each factor has only one simplex in degree `k + 1`. -/
theorem exact_of_axes {X Y : SSet.{0}} {k : ℕ}
    (hx : Subsingleton (X _⦋k+1⦌)) (hy : Subsingleton (Y _⦋k+1⦌))
    (a : X _⦋0⦌) (b : Y _⦋0⦌) (p : X ⊗ Y ⟶ cochains (ZMod 2) (k+3))
    (hp : p ≫ coboundaryToCocycles (ZMod 2) (k+3) = emZero (k+4))
    (hl : lift (𝟙 X) (SSet.const b) ≫ p = coZero (k+3))
    (hr : lift (SSet.const a) (𝟙 Y) ≫ p = coZero (k+3)) :
    ∃ w : X ⊗ Y ⟶ cochains (ZMod 2) (k+2),
      w ≫ coboundaryToCocycles (ZMod 2) (k+2) ≫ (cocycles (ZMod 2) (k+3)).ι = p := by
  obtain ⟨F, hF⟩ := exists_mixed hx hy a b p hp hl hr
  obtain ⟨w, hw⟩ := F.exists_primitive_map
  refine ⟨w, (ncEquiv _ (k+3)).injective (Subtype.ext ?_)⟩
  funext ⟨x, y⟩
  refine (boundary_evaluation w (x, y)).trans ?_
  refine Eq.trans ?_ ((F.formula x y).trans (hF x y))
  exact Finset.sum_congr rfl fun i _ ↦ hw (X.δ i x) (Y.δ i y)

end HigherToposTheory.WielandTower.MixedNext
