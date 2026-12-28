module

public import HigherToposTheory.Chapter7.WielandSquareProbeFront
public import HigherToposTheory.Chapter7.WielandSquareProbeAW

/-!
# Cup products on the six (2,2)-shuffles

For the detector in HTT Warning 7.2.2.31, only the shuffle taking both steps
in the first cup factor before either step in the second can contribute.
-/

public section

open CategoryTheory SSet Simplicial CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.SquareProbe

open SimplicialSteenrod

variable {X Y : SSet.{0}}

private theorem sum_faces (a : X ⟶ EM 2) (b : Y ⟶ EM 2) (u : X _⦋2⦌) (v : Y _⦋2⦌)
    (p q : Fin 6 → (⦋2⦌ ⟶ ⦋2⦌)) (k : Fin 6)
    (h : ∀ i, (p i = 𝟙 _ ∧ q i = 𝟙 _ ∧ i = k) ∨
      (¬ Function.Injective (p i).toOrderHom ∧ i ≠ k)) :
    ∑ i, (a.app _ u).val.val (p i) * (b.app _ v).val.val (q i) = emEval a u * emEval b v := by
  rw [Fintype.sum_eq_single k]
  · obtain ⟨hp, hq, _⟩ := (h k).resolve_right fun hn => hn.2 rfl
    rw [hp, hq]
    rfl
  · intro i hi
    obtain ⟨hn, _⟩ := (h i).resolve_left fun he => hi he.2.2
    rw [(a.app _ u).val.property (p i) (mt SimplexCategory.mono_iff_injective.mp hn), zero_mul]

/-- In projection order, only the path XXYY contributes. -/
theorem eval_left (a : X ⟶ EM 2) (b : Y ⟶ EM 2) (u : X _⦋2⦌) (v : Y _⦋2⦌) :
    ∑ i, emEval (cupKCocycles (fst X Y ≫ a) (snd X Y ≫ b)) (shuffle u v i) =
      emEval a u * emEval b v := by
  simp_rw [shuffle, eval_cup]
  exact sum_faces a b u v (fun i => frontFace 2 2 ≫ L i) (fun i => backFace 2 2 ≫ R i) 0 front

/-- In reversed projection order, only the path YYXX contributes. -/
theorem eval_right (a : Y ⟶ EM 2) (b : X ⟶ EM 2) (u : X _⦋2⦌) (v : Y _⦋2⦌) :
    ∑ i, emEval (cupKCocycles (snd X Y ≫ a) (fst X Y ≫ b)) (shuffle u v i) =
      emEval a v * emEval b u := by
  simp_rw [shuffle, eval_swap]
  exact sum_faces a b v u (fun i => frontFace 2 2 ≫ R i) (fun i => backFace 2 2 ≫ L i) 5 back

end HigherToposTheory.WielandTower.SquareProbe
