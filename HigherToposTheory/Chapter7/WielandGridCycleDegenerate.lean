module

public import HigherToposTheory.Chapter7.WielandGridCycleData
public import HigherToposTheory.Chapter7.WielandGridCycleAxes
public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedCochain

/-!
# Vanishing on the axes of a shuffle

After either coordinate is made constant, the shuffle factors through
the other projection. Positive dimensions make both projections nonmonic.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.GridCycle

open SimplicialEilenbergMacLane GridPath

private lemma eval_lower {Z : SSet.{0}} {m n : ℕ} (f : Z ⟶ EM m)
    (θ : ⦋m⦌ ⟶ ⦋n⦌) (h : n < m) (z : Z _⦋n⦌) :
    emEval f (Z.map θ.op z) = 0 :=
  (ncEquiv Z m (f ≫ (cocycles (ZMod 2) m).ι)).property _ z θ
    (fun _ ↦ h.not_ge (SimplexCategory.le_of_mono θ))

/-- The three axis terms in the reduced evaluation of a shuffle vanish. -/
public theorem axes_zero {X Y : SSet.{0}} {p q : ℕ}
    (x : X _⦋0⦌) (y : Y _⦋0⦌) (u : X _⦋p + 1⦌) (v : Y _⦋q + 1⦌)
    (a : Grid (p + 1) (q + 1)) (f : X ⊗ Y ⟶ EM (p + 1 + (q + 1))) :
    let w := shuffle u v a
    emEval f ((U x Y).app _ w) = 0 ∧ emEval f ((V X y).app _ w) = 0 ∧
      emEval f ((V X y).app _ ((U x Y).app _ w)) = 0 :=
  ⟨eval_lower (lift (SSet.const x) (𝟙 Y) ≫ f) (right a) (by omega) v,
   eval_lower (lift (𝟙 X) (SSet.const y) ≫ f) (left a) (by omega) u,
   eval_lower (lift (SSet.const x) (𝟙 Y) ≫ V X y ≫ f) (right a) (by omega) v⟩

end HigherToposTheory.WielandTower.GridCycle
