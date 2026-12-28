module

public import HigherToposTheory.Chapter7.WielandPrimitiveTransfer
import HigherToposTheory.Chapter7.WielandPrimitivePositive

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

/-- A degree-zero natural chain map admits a natural primitive if it kills
the universal vertex. -/
public theorem onGen : ∀ z : Raw 0, Natural z → gen 0 ≫ z ⦋0⦌ 0 = 0 → Closed z →
    ∃ h : Raw 1, Natural h ∧ bd h = z := by
  intro z hz e cz
  apply primitiveOfLocal z hz
  intro h i hp hr
  suffices ∃ y : R ⟶ (T ⦋i⦌).X (0+1+i),
      y ≫ (T ⦋i⦌).d (0+1+i) (0+i) = gen i ≫ (z - bd h) ⦋i⦌ i by
    obtain ⟨y, hy⟩ := this
    exact liftAt (fun m => (z - bd h) m i) (fun f => hr f i) y hy
  cases i with
  | zero =>
    -- At the vertex only the negative of the partial primitive remains.
    refine ⟨-(gen 0 ≫ h ⦋0⦌ 0), ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, Preadditive.comp_sub, e, zero_sub, bd, lower,
      add_zero (_ ≫ _), Preadditive.neg_comp, Category.assoc]
  | succ j =>
    have cr : Closed (z - bd h) := by
      intro a m i
      simp only [Pi.sub_apply, Preadditive.sub_comp, Preadditive.comp_sub,
        cz a m i, bd_closed h a m i]
    have c := cr rfl ⦋j+1⦌ j
    rw [hp _ j rfl, comp_zero] at c
    rw [show 0+1+(j+1) = 0+j+2 by omega]
    exact fill_positive _ (0+j) _ (by erw [Category.assoc, c, comp_zero])

/-- Vanishing at the point suffices for a natural primitive. -/
public theorem edge (z : Raw 0) (hz : Natural z) (e : z ⦋0⦌ 0 = 0) (cz : Closed z) :
    ∃ h : Raw 1, Natural h ∧ bd h = z :=
  onGen z hz (by rw [e, comp_zero]) cz

end HigherToposTheory.WielandTower.FourOp.Primitive
