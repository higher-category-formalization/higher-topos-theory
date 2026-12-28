module

public import HigherToposTheory.Chapter7.WielandCyclicLoopCoordinate
public import HigherToposTheory.Chapter7.WielandLoopReflection

/-!
# Detecting cyclic loop coefficients

For the connecting classes in HTT Warning 7.2.2.31, reflection of relative
homotopies reduces the comparison in positive loop degree to evaluation
on the alternating simplex. In loop degree zero the coefficient vanishes.
-/

public section

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialEilenbergMacLane

/-- Desuspending a cyclic loop recovers its alternating-simplex coefficient. -/
theorem evalAlt_of_loopCoboundary {m : ℕ} (a : B2 ⟶ EM m)
    (ha : a.app _ b2 = zeroVertex (ZMod 2) m)
    (b : {z : ZMod 2 // m + 1 - 1 = 0 → z = 0})
    (h : RelCylinder (loopSides b2) (loopCoboundary a) (cyclicLoopCoordinate (m + 1) b)) :
    evalAlt a = b.val := by
  obtain ⟨H, h₀, h₁, _⟩ :=
    relCylinder_of_loopCoboundary b2 a (realizeCoefficient m b) ha (realizeCoefficient_point m b) h
  have h' : SSet.Homotopy a (realizeCoefficient m b) :=
    ⟨H, h₀, h₁, by ext ⟨n⟩ ⟨⟨_, hx⟩, _⟩; exact hx.elim⟩
  exact (evalAlt_eq_of_homotopy h').trans (evalAlt_realizeCoefficient m b)

/-- Relative homotopy of cyclic loop representatives forces equality of coefficients. -/
theorem cyclicLoopCoordinate_injective (m : ℕ) (a b : {z : ZMod 2 // m - 1 = 0 → z = 0})
    (h : RelCylinder (loopSides b2) (cyclicLoopCoordinate m a) (cyclicLoopCoordinate m b)) :
    a = b := by
  apply Subtype.ext
  cases m with
  | zero => exact (a.property rfl).trans (b.property rfl).symm
  | succ n =>
    exact (evalAlt_realizeCoefficient n a).symm.trans
      (evalAlt_of_loopCoboundary _ (realizeCoefficient_point n a) b h)

end HigherToposTheory.WielandTower
