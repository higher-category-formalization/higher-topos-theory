module

public import HigherToposTheory.Chapter7.WielandPrimitivePrevious
public import HigherToposTheory.Chapter7.WielandPrimitiveTransfer

/-!
# Solving the residual equation in one input degree

The previous component vanishes, so the residual on the universal simplex
is a cycle in the output complex. Only this one cycle needs a choice of
primitive. Transfer then supplies a natural family on all simplices.
-/

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange

private theorem reindex (m : SimplexCategory) (n a b : ℕ)
    (ea : a = n+1) (eb : b = n+2) (z : R ⟶ (T m).X a)
    (hz : z ≫ (T m).d a n = 0) :
    ∃ y : R ⟶ (T m).X b, y ≫ (T m).d b a = z := by
  subst a b
  exact fill_positive m n z hz

/-- Solve the output boundary equation naturally at input degree `i` once
the residual vanishes in the preceding degree. -/
public theorem solve {k : ℕ} (r : Raw (k+1)) (hr : Natural r) (hc : bd r = 0)
    (i : ℕ) (hp : Prev r i) :
    ∃ h : ∀ m, (K.obj m).X i ⟶ (T m).X (k+2+i),
      (∀ {m l} (f : m ⟶ l), (K.map f).f i ≫ h l = h m ≫ (Tmap f).f (k+2+i)) ∧
      ∀ m, h m ≫ (T m).d (k+2+i) (k+1+i) = r m i := by
  have e : lower r ⦋i⦌ i = 0 := by
    cases i with
    | zero => rfl
    | succ j => rw [lower, hp _ j rfl, zero_comp, comp_zero]
  have c : bd r ⦋i⦌ i = 0 := by rw [hc]; rfl
  rw [bd, e, add_zero] at c
  obtain ⟨y, hy⟩ := reindex ⦋i⦌ (k+i) (k+1+i) (k+2+i) (by omega) (by omega)
    (gen i ≫ r ⦋i⦌ i) (by rw [Category.assoc, c, comp_zero])
  exact liftAt (fun m => r m i) (fun f => hr f i) y hy

end HigherToposTheory.WielandTower.FourOp.Primitive
