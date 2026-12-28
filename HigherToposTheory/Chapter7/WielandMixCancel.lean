module

public import HigherToposTheory.Chapter7.WielandMixList
public import HigherToposTheory.Chapter7.WielandMixSum
import HigherToposTheory.Chapter7.WielandMixBridge

/-!
# Removing the paired mixed terms

A comparison before projection to the diagonal can contain a finite list
of paired terms in either order. Adding the normalized corrections removes
these terms before taking cohomology classes.
-/

public section

open CategoryTheory
namespace HigherToposTheory.WielandTower
open SimplicialEilenbergMacLane SimplicialSteenrod

private theorem cancel_pair {α : Type} (a b : α → ZMod 2) : a + b + b = a := by
  funext x
  simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]

/-- A primitive for the two rows together with any paired terms suffices. -/
theorem mix_cancel (b n j l : ℕ) (L : List (MixPair n (n + b + 1)))
    (p : EM n ⟶ cochains (ZMod 2) (n + b + 1))
    (hp : ∀ {m : SimplexCategoryᵒᵖ} (x : (EM n).obj m),
      cobdry (p.app m x).1 = ((mixRow b n j).app m x).1.1 +
        ((mixRow b n l).app m x).1.1 + (L.map fun u => mixPairValue u x.1.1).sum) :
    triSum (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) j =
      triSum (triEntry (ordinarySquares (EM n)) b n (emGenerator n)) l := by
  rw [← mixRow_class, ← mixRow_class]
  apply mixRow_eq_of_cobdry b n j l (mixCochainSum [p, mixCorrections (𝟙 (EM n)) L])
  intro m x
  rw [mixCochainSum_app, List.map_cons, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_cons, List.sum_nil, add_zero, cobdry_add, hp,
    mixCorrections_cobdry]
  exact cancel_pair _ _

end HigherToposTheory.WielandTower
