module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Alexander–Whitney evaluation on a grid shuffle

For the external product test in HTT Warning 7.2.2.31, the cup order determines
which grid projection receives the front face. The degrees stay fixed in both orders.
-/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open GridPath SimplicialSteenrod

variable {X Y : SSet.{0}} {p q : ℕ}

/-- The front face follows the left projection and the back face follows the right. -/
theorem eval_cup (f : X ⟶ EM p) (g : Y ⟶ EM q) (u : X _⦋p⦌) (v : Y _⦋q⦌)
    (a : Grid p q) :
    emEval (cupKCocycles (fst X Y ≫ f) (snd X Y ≫ g)) (shuffle u v a) =
      (f.app _ u).val.val (frontFace p q ≫ left a) *
        (g.app _ v).val.val (backFace p q ≫ right a) := by
  refine (cupKFun_zero_eq_awCup (f.app _ (X.map (left a).op u)).1.1
    (g.app _ (Y.map (right a).op v)).1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, f.naturality_apply, g.naturality_apply]
  rfl

/-- With the projections exchanged, the front face follows the right projection. -/
theorem eval_swap (f : Y ⟶ EM p) (g : X ⟶ EM q) (u : X _⦋p⦌) (v : Y _⦋q⦌)
    (a : Grid p q) :
    emEval (cupKCocycles (snd X Y ≫ f) (fst X Y ≫ g)) (shuffle u v a) =
      (f.app _ v).val.val (frontFace p q ≫ right a) *
        (g.app _ u).val.val (backFace p q ≫ left a) := by
  refine (cupKFun_zero_eq_awCup (f.app _ (Y.map (right a).op v)).1.1
    (g.app _ (X.map (left a).op u)).1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, f.naturality_apply, g.naturality_apply]
  rfl

end HigherToposTheory.WielandTower.GridCycle
