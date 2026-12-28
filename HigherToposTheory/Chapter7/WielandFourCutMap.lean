module
public import HigherToposTheory.Chapter7.WielandFourCutBase

public section
open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

/-- An additive map commutes with the sum over cuts if it commutes with
postcomposition of the two faces in each summand. -/
theorem allCuts_map {A B : Type} [AddCommMonoid A] [AddCommMonoid B]
    {N : ℕ} {m l : SimplexCategory} (k : ℕ) (β : ⦋N⦌ ⟶ m) (θ : m ⟶ l)
    (f : ∀ p q : ℕ, p+q = N+k → (⦋p⦌ ⟶ m) → (⦋q⦌ ⟶ m) → A)
    (g : ∀ p q : ℕ, p+q = N+k → (⦋p⦌ ⟶ l) → (⦋q⦌ ⟶ l) → B)
    (e : A →+ B) (h : ∀ p q a u v, e (f p q a u v) = g p q a (u ≫ θ) (v ≫ θ)) :
    e (allCuts k β f) = allCuts k (β ≫ θ) g := by
  simp only [allCuts, cut, map_sum, apply_dite e, map_zero, h, Category.assoc]

end HigherToposTheory.WielandTower.FourOp.Specialize
