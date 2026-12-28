module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# The cup power step in degree one

For HTT Warning 7.2.2.31, cupping on the right with the fundamental class
preserves the value one on simplices whose consecutive edges all have value one.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The front face inherits the first `k` edges, and the back face is the last edge. -/
theorem one_cup_step {k : ℕ} (f : EM 1 ⟶ EM k)
    (hf : ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
      (f.app _ x).1.1 (𝟙 _) = 1)
    (x : (EM 1) _⦋k+1⦌) (h : ∀ i : Fin (k+1), x.1.1 (SimplexCategory.mkOfSucc i) = 1) :
    ((cupKCocycles f (𝟙 (EM 1))).app _ x).1.1 (𝟙 _) = 1 := by
  have hfront : (f.app _ x).1.1 (frontFace k 1) = 1 := by
    have hx := hf ((EM 1).map (frontFace k 1).op x) (by
      intro i
      change x.1.1 (SimplexCategory.mkOfSucc i ≫ frontFace k 1) = 1
      rw [show SimplexCategory.mkOfSucc i ≫ frontFace k 1 =
        SimplexCategory.mkOfSucc i.castSucc from SimplexCategory.Hom.ext_one_left _ _]
      exact h i.castSucc)
    rw [f.naturality_apply] at hx
    change (f.app _ x).1.1 (𝟙 _ ≫ frontFace k 1) = 1 at hx
    rwa [Category.id_comp] at hx
  have hback : backFace k 1 = SimplexCategory.mkOfSucc (Fin.last k) :=
    SimplexCategory.Hom.ext_one_left _ _
  refine (cupKFun_zero_eq_awCup (f.app _ x).1.1 x.1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, hfront, hback, h, one_mul]

end HigherToposTheory.WielandTower
