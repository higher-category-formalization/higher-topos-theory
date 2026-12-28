module

public import HigherToposTheory.Chapter7.WielandFourCutMap
public import HigherToposTheory.Chapter7.WielandFourCutJoin
public import HigherToposTheory.Chapter7.WielandFourCutBase
public import HigherToposTheory.Chapter7.WielandSwapPairs

/-!
# Output permutations on the oriented cuts
-/

@[expose] public section

open CategoryTheory MonoidalCategory SSet
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

theorem output_a (m : SimplexCategory) : output a m = Swap.inner m := by
  apply Does.unique (spec a)
  intro x
  unfold Swap.inner quad
  rw [mapPair, flipPair, flipPair]
  rfl

theorem output_b (m : SimplexCategory) : output b m = Swap.outer m := by
  apply Does.unique (spec b)
  intro x
  unfold Swap.outer quad
  rw [flipPair]
  rfl

theorem rho_a (m : SimplexCategory) (n i : ℕ) (z : Obj n) :
    ((rho a).f n z).val m i = z.val m i ≫ (Swap.inner m).f (n+i) := by
  rw [rho, Swap.act_val, ← output_a]
  rfl

theorem rho_b (m : SimplexCategory) (n i : ℕ) (z : Obj n) :
    ((rho b).f n z).val m i = z.val m i ≫ (Swap.outer m).f (n+i) := by
  rw [rho, Swap.act_val, ← output_b]
  rfl

private theorem throughCuts {A : ModuleCat.{0} (ZMod 2)} {N : ℕ} {m : SimplexCategory}
    (k : ℕ) (β : ⦋N⦌ ⟶ m)
    (f g : ∀ p q : ℕ, p+q = N+k → (⦋p⦌ ⟶ m) → (⦋q⦌ ⟶ m) → A)
    (e : A ⟶ A) (h : ∀ p q a u v, e (f p q a u v) = g p q a u v) :
    e (allCuts k β f) = allCuts k β g := by
  have he :=
    allCuts_map k β (𝟙 m) f g e.hom.toAddMonoidHom (by
      intro p q a u v
      rw [Category.comp_id, Category.comp_id]
      exact h p q a u v)
  rw [Category.comp_id] at he
  exact he

private theorem toggle (x : ZMod 2) : x + 1 = 0 ↔ x ≠ 0 := by
  revert x
  decide

theorem inner_flip {N : ℕ} {m : SimplexCategory} (s : ℕ) (x : ZMod 2)
    (β : ⦋N⦌ ⟶ m) :
    (Swap.braid (K.obj m) (K.obj m)).f (N+s) (innerCut s x β) =
      innerCut s (x+1) β := by
  unfold innerCut
  apply throughCuts
  intro p q h l r
  simp only [toggle, ne_eq]
  by_cases hx : x = 0 <;> simp only [hx, not_true_eq_false, not_false_eq_true,
    ite_true, ite_false, joinCut, Swap.braid_tmul]

theorem four_b {N n : ℕ} {m : SimplexCategory} (k s t : ℕ)
    (hn : k+(s+t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m) :
    (output b m).f (n+N) (fourCut k s t hn z x y β) =
      fourCut k t s (by omega) (z+1) y x β := by
  rw [output_b]
  unfold fourCut Swap.outer
  apply throughCuts
  intro p q h l r
  simp only [toggle, ne_eq]
  by_cases hz : z = 0 <;> simp only [hz, not_true_eq_false, not_false_eq_true,
    ite_true, ite_false, joinCut, Swap.braid_tmul]

theorem four_a {N n : ℕ} {m : SimplexCategory} (k s t : ℕ)
    (hn : k+(s+t) = n) (z x y : ZMod 2) (β : ⦋N⦌ ⟶ m) :
    (output a m).f (n+N) (fourCut k s t hn z x y β) =
      fourCut k s t hn z (x+1) (y+1) β := by
  rw [output_a]
  unfold fourCut Swap.inner
  apply throughCuts
  intro p q h l r
  split <;> rw [join_map, inner_flip, inner_flip]


end HigherToposTheory.WielandTower.FourOp.Specialize
