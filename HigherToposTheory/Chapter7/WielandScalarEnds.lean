module

import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Endpoint faces of alternating cup products

Deleting the first vertex shifts both alternating strings by one.
Deleting the last vertex preserves both starting bits.
-/

open CategoryTheory CategoryTheory.Limits SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

private lemma alt_first (p s : ℕ) (x : ZMod 2) :
    (fun f : ⦋s⦌ ⟶ ⦋p⦌ => alt (p+1) s x (f ≫ SimplexCategory.δ 0)) =
      alt p s (x+1) := by
  funext f
  unfold alt
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro j
  change (((Fin.succAbove 0 (f.toOrderHom j)).val : ZMod 2) = _) ↔ _
  rw [Fin.zero_succAbove, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    ← eq_sub_iff_add_eq, sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_right_comm x]

private lemma alt_last (p s : ℕ) (x : ZMod 2) :
    (fun f : ⦋s⦌ ⟶ ⦋p⦌ => alt (p+1) s x (f ≫ SimplexCategory.δ (Fin.last (p+1)))) =
      alt p s x := by
  funext f
  unfold alt
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro j
  change ((((Fin.last (p+1)).succAbove (f.toOrderHom j)).val : ZMod 2) = _) ↔ _
  rw [Fin.succAbove_last, Fin.val_castSucc]

private lemma first (p i s t : ℕ) (h : s+t = p+i) (x y : ZMod 2) :
    cupKFun (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y) (SimplexCategory.δ 0) =
      coeff p i s t h (x+1) (y+1) := by
  simpa only [Category.id_comp, alt_first, coeff] using
    (cupKFun_comp (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y)
      (SimplexCategory.δ 0) (𝟙 ⦋p⦌)).symm

private lemma last (p i s t : ℕ) (h : s+t = p+i) (x y : ZMod 2) :
    cupKFun (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y)
      (SimplexCategory.δ (Fin.last (p+1))) = coeff p i s t h x y := by
  simpa only [Category.id_comp, alt_last, coeff] using
    (cupKFun_comp (N := p) (k := i) h (alt (p+1) s x) (alt (p+1) t y)
      (SimplexCategory.δ (Fin.last (p+1))) (𝟙 ⦋p⦌)).symm

end HigherToposTheory.WielandTower.ShuffleWeight
