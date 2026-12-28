module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Cup squares on the degree-one Eilenberg–MacLane space

For the power-of-two induction in HTT Warning 7.2.2.31, the two factors of
the Alexander–Whitney cup square read the first and last blocks of edges.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Cupping a representative with itself preserves evaluation at one on simplices
whose consecutive edges all have value one. -/
theorem one_cup_double {k : ℕ} (f : EM 1 ⟶ EM k)
    (H : ∀ x : (EM 1) _⦋k⦌, (∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) = 1) →
      (f.app _ x).1.1 (𝟙 _) = 1)
    (x : (EM 1) _⦋k + k⦌)
    (h : ∀ i : Fin (k + k), x.1.1 (SimplexCategory.mkOfSucc i) = 1) :
    ((cupKCocycles f f).app _ x).1.1 (𝟙 _) = 1 := by
  have face (θ : ⦋k⦌ ⟶ ⦋k + k⦌)
      (hθ : ∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i ≫ θ) = 1) :
      (f.app _ x).1.1 θ = 1 := by
    have hx := H ((EM 1).map θ.op x) hθ
    rw [f.naturality_apply] at hx
    change (f.app _ x).1.1 (𝟙 _ ≫ θ) = 1 at hx
    rwa [Category.id_comp] at hx
  have hfront : (f.app _ x).1.1 (frontFace k k) = 1 := by
    apply face
    intro i
    rw [show SimplexCategory.mkOfSucc i ≫ frontFace k k =
      SimplexCategory.mkOfSucc (i.castAdd k) from SimplexCategory.Hom.ext_one_left _ _]
    exact h (i.castAdd k)
  have hback : (f.app _ x).1.1 (backFace k k) = 1 := by
    apply face
    intro i
    rw [show SimplexCategory.mkOfSucc i ≫ backFace k k =
      SimplexCategory.mkOfSucc (Fin.natAdd k i) from SimplexCategory.Hom.ext_one_left _ _]
    exact h (Fin.natAdd k i)
  refine (cupKFun_zero_eq_awCup (f.app _ x).1.1 (f.app _ x).1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, hfront, hback, one_mul]

end HigherToposTheory.WielandTower
