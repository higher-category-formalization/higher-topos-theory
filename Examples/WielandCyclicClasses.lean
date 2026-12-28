module

import HigherToposTheory.Chapter7.WielandCyclicClasses

/-!
# Pointed classes from the cyclic nerve to products of cocycle complexes
-/

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open ClassifyingSteenrod

-- Select degree one independently of degree two, with degree zero forced to vanish.
example :
    ∃ c : PClass b2 (gemPoint (fun i : Fin 3 => i.val)),
      let a := cyclicClassEquiv (fun i : Fin 3 => i.val) c
      (a 0).val = 0 ∧ (a 1).val = 1 ∧ (a 2).val = 0 := by
  let d := fun i : Fin 3 => i.val
  let a : PositiveTuple d := fun i => ⟨if i.val = 1 then 1 else 0, by
    intro h
    simp [show i.val = 0 from h]⟩
  refine ⟨(cyclicClassEquiv d).symm a, ?_⟩
  dsimp only
  rw [Equiv.apply_symm_apply]
  exact ⟨rfl, rfl, rfl⟩

variable {ι : Type} (d : ι → ℕ)

-- Every permitted family gives a unique representative with the prescribed evaluations.
example (a : PositiveTuple d) :
    ∃! f : PMap b2 (gemPoint d), ∀ i, evalAlt (f.map ≫ gemProjection d i) = (a i).val := by
  refine ⟨(cyclicMapEquiv d).symm a, ?_, ?_⟩
  · intro i
    rw [← cyclicClassEquiv_mk]
    exact congrArg (fun t : PositiveTuple d => (t i).val) ((cyclicClassEquiv d).apply_symm_apply a)
  · intro g hg
    apply (cyclicMapEquiv d).injective
    rw [Equiv.apply_symm_apply]
    exact funext fun i => Subtype.ext (hg i)

-- A nonzero positive coordinate separates the class from the constant map.
example (i : ι) (hi : 0 < d i) :
    ∃ c : PClass b2 (gemPoint d), c ≠ RelativeMorphism.const.homotopyClass ∧
      ∀ j, 0 < d j → (cyclicClassEquiv d c j).val = 1 := by
  let a : PositiveTuple d := fun j => ⟨if d j = 0 then 0 else 1, fun h => ite_eq_left h⟩
  refine ⟨(cyclicClassEquiv d).symm a, ?_, ?_⟩
  · intro h
    have e := congrArg (cyclicClassEquiv d) h
    rw [Equiv.apply_symm_apply, cyclicClassEquiv_const] at e
    have hi' := congrArg Subtype.val (congrFun e i)
    simp [a, hi.ne'] at hi'
  · intro j hj
    rw [Equiv.apply_symm_apply]
    exact ite_eq_right hj.ne'

-- Vanishing of all positive coordinates suffices to detect the constant class.
example (c : PClass b2 (gemPoint d))
    (h : ∀ i, 0 < d i → (cyclicClassEquiv d c i).val = 0) :
    c = RelativeMorphism.const.homotopyClass := by
  apply (cyclicClassEquiv d).injective
  rw [cyclicClassEquiv_const]
  funext i
  apply Subtype.ext
  rcases Nat.eq_zero_or_pos (d i) with hi | hi
  · exact (cyclicClassEquiv d c i).property hi
  · exact h i hi

example (i : ι) (hi : d i = 0) :
    ¬ ∃ f : PMap b2 (gemPoint d), evalAlt (f.map ≫ gemProjection d i) ≠ 0 := by
  rintro ⟨f, hf⟩
  apply hf
  rw [← cyclicClassEquiv_mk]
  exact (cyclicClassEquiv d f.homotopyClass i).property hi

end HigherToposTheory.WielandTower
