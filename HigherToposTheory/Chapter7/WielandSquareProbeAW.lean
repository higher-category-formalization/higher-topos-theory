module

public import HigherToposTheory.Chapter7.WielandEMEvaluation

/-!
# Alexander–Whitney evaluation on pairs of reindexed 2-simplices

For the six-shuffle test in HTT Warning 7.2.2.31, the order of the factors
determines which projection receives the front face.
-/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

open SimplicialSteenrod

variable {X Y : SSet.{0}}

/-- Evaluate the first factor on the front face and the second on the back face. -/
lemma eval_cup (a : X ⟶ EM 2) (b : Y ⟶ EM 2) (u : X _⦋2⦌) (v : Y _⦋2⦌)
    (p q : ⦋4⦌ ⟶ ⦋2⦌) :
    emEval (cupKCocycles (fst X Y ≫ a) (snd X Y ≫ b)) (X.map p.op u, Y.map q.op v) =
      (a.app _ u).val.val (frontFace 2 2 ≫ p) * (b.app _ v).val.val (backFace 2 2 ≫ q) := by
  refine (cupKFun_zero_eq_awCup (a.app _ (X.map p.op u)).1.1
    (b.app _ (Y.map q.op v)).1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, a.naturality_apply, b.naturality_apply]
  rfl

/-- In the opposite cup order the front face belongs to the second projection. -/
lemma eval_swap (a : Y ⟶ EM 2) (b : X ⟶ EM 2) (u : X _⦋2⦌) (v : Y _⦋2⦌)
    (p q : ⦋4⦌ ⟶ ⦋2⦌) :
    emEval (cupKCocycles (snd X Y ≫ a) (fst X Y ≫ b)) (X.map p.op u, Y.map q.op v) =
      (a.app _ v).val.val (frontFace 2 2 ≫ q) * (b.app _ u).val.val (backFace 2 2 ≫ p) := by
  refine (cupKFun_zero_eq_awCup (a.app _ (Y.map q.op v)).1.1
    (b.app _ (X.map p.op u)).1.1 (𝟙 _)).trans ?_
  rw [Category.comp_id, Category.comp_id, a.naturality_apply, b.naturality_apply]
  rfl

end HigherToposTheory.WielandTower.SquareProbe
