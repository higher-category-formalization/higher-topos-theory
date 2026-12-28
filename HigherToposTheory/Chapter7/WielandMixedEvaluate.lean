module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Mixed simplices in the degree-one primitive test

For HTT Warning 7.2.2.31, evaluate a representative after addition on pairs
of simplices whose consecutive edge values sum to one.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Addition sends a complementary pair to a simplex on which the unary test applies. -/
theorem one_mixed_evaluate {k : ℕ} (f : EM 1 ⟶ EM k)
    (H : ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
      (f.app _ x).1.1 (𝟙 _) = 1)
    (x y : (EM 1) _⦋k⦌)
    (h : ∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) +
      y.1.1 (SimplexCategory.mkOfSucc i) = 1) :
    ((emAdd (CategoryTheory.CartesianMonoidalCategory.fst (EM 1) (EM 1))
      (CategoryTheory.CartesianMonoidalCategory.snd (EM 1) (EM 1)) ≫ f).app _
      (x, y)).1.1 (𝟙 _) = 1 := by
  refine H ((emAdd (CartesianMonoidalCategory.fst (EM 1) (EM 1))
    (CartesianMonoidalCategory.snd (EM 1) (EM 1))).app _ (x, y)) ?_
  intro i
  erw [emAdd_app_val]
  exact h i

end HigherToposTheory.WielandTower
