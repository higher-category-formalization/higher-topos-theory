module

public import HigherToposTheory.Chapter7.WielandGlobalPrimitive
public import HigherToposTheory.Chapter7.WielandSixExtension

/-!
# The boundary of the two full rows

Evaluate the shuffle prism on the universal cocycle. The same prism works
on every simplex, so its face sum computes the coboundary of a single
normalized cochain.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The sum of the two orders of the expanded four-face row is a coboundary. -/
theorem fullBoundary (b n j l : ℕ) (h : j+l+b+2 = 3*n) : FourFace.Boundary b n j l h := by
  obtain ⟨z, hz⟩ := nested_onCuts.fullRows_faces nested_faces j l
  refine ⟨emPrism z n (n+b+1), ?_⟩
  intro m x
  funext β
  have e := hz m.unop n b (emForm x) (emForm_closed x) h β
  rw [funext (emForm_leaf x)] at e
  simp only [Pi.add_apply, cobdry_zmod2_apply, e, add_assoc, zmod2_add_self, add_zero]
  exact Finset.sum_congr rfl fun i _ => emPrism_apply z x (SimplexCategory.δ i ≫ β)

end HigherToposTheory.WielandTower.FourOp.Specialize
