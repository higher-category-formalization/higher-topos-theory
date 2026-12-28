module

import HigherToposTheory.Chapter7.WielandRelativeAdd
import HigherToposTheory.Chapter7.CyclicNerveCohomology

/-!
# Additivity of Sq¹ relative to the second axis

Only the first projection vanishes on this axis. Complementary degeneracies
of the bar generator distinguish the two ends of the relative homotopy.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod SimplicialSteenrod SimplicialEilenbergMacLane

example :
    let A := Subcomplex.range (lift (emZero 1) (𝟙 (EM 1)))
    let a := fst (EM 1) (EM 1)
    let b := snd (EM 1) (EM 1)
    let f := emAdd a b ≫ steenrodSq 1 1
    let g := emAdd (a ≫ steenrodSq 1 1) (b ≫ steenrodSq 1 1)
    A.ι ≫ a = emZero 1 ∧ A.ι ≫ b ≠ emZero 1 ∧ RelCylinder A f g ∧ f ≠ g := by
  intro A a b f g
  let c : (EM 1) _⦋1⦌ := (barCocycle2 1).app _ (altSimplex 1)
  have hc : c.1.1 (𝟙 _) = 1 := evalAlt_barCocycle2 1
  have ha : A.ι ≫ a = emZero 1 := by
    ext m ⟨_, y, rfl⟩
    rfl
  refine ⟨ha, ?_, steenrodSq_add_relCylinder A 1 1 a b (.inl ha), ?_⟩
  · intro h
    let z : A.toSSet _⦋1⦌ := ⟨_, c, rfl⟩
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app h _) z
    exact one_ne_zero (hc.symm.trans (congrArg (fun p => p.1.1 (𝟙 _)) e))
  let x := (EM 1).map (SimplexCategory.σ (1 : Fin 2)).op c
  let y := (EM 1).map (SimplexCategory.σ (0 : Fin 2)).op c
  have hx : x.1.1 (frontFace 1 1) = 1 := by
    change c.1.1 (frontFace 1 1 ≫ SimplexCategory.σ 1) = 1
    rwa [show frontFace 1 1 ≫ SimplexCategory.σ 1 = 𝟙 _ by ext j; fin_cases j <;> rfl]
  have hy : y.1.1 (backFace 1 1) = 1 := by
    change c.1.1 (backFace 1 1 ≫ SimplexCategory.σ 0) = 1
    rwa [show backFace 1 1 ≫ SimplexCategory.σ 0 = 𝟙 _ by ext j; fin_cases j <;> rfl]
  have hx' : x.1.1 (backFace 1 1) = 0 := by
    apply c.1.2 (backFace 1 1 ≫ SimplexCategory.σ 1)
    rw [SimplexCategory.mono_iff_injective]
    exact fun h => zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
  have hy' : y.1.1 (frontFace 1 1) = 0 := by
    apply c.1.2 (frontFace 1 1 ≫ SimplexCategory.σ 0)
    rw [SimplexCategory.mono_iff_injective]
    exact fun h => zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl)
  intro he
  let pair : (EM 1 ⊗ EM 1) _⦋2⦌ := (x, y)
  have ep := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋2⦌)) pair
  have e := congrArg (fun p : (EM 2) _⦋2⦌ => p.1.1 (𝟙 ⦋2⦌)) ep
  change steenrodSqFun 1 1 (x.1.1 + y.1.1) (𝟙 _) =
    steenrodSqFun 1 1 x.1.1 (𝟙 _) + steenrodSqFun 1 1 y.1.1 (𝟙 _) at e
  simp only [steenrodSqFun, le_refl, ↓reduceDIte, Nat.sub_self, cupKFun_zero_eq_awCup,
    Category.comp_id, Pi.add_apply, hx, hy, hx', hy'] at e
  simp at e

end HigherToposTheory.WielandTower
