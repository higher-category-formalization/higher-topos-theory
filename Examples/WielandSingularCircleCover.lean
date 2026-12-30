module

import HigherToposTheory.Chapter7.WielandSingularCircleCover

/-! The degree-two period cover has distinct singular lifts of a constant path. -/

noncomputable section

open CategoryTheory Opposite SSet Convexity HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandSingularCircleCover

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The constant singular path at the smaller-circle origin has distinct lifts
with chosen starting values 0 and the nontrivial kernel translation by 2. -/
example :
    let T := (wielandCircleFunctor 2).obj ⟨1⟩
    let f := (T.toSSetObjEquiv (op ⦋1⦌)).symm (ContinuousMap.const _ (0 : wielandCircle 2 1))
    ∃ g₀ g₁ : (wielandSingularCircleFunctor 2).obj ⟨2⟩ _⦋1⦌,
      g₀ ≠ g₁ ∧
      ((wielandSingularCircleFunctor 2).map (proj (by decide : 1 ≤ 2))).app _ g₀ = f ∧
      ((wielandSingularCircleFunctor 2).map (proj (by decide : 1 ≤ 2))).app _ g₁ = f := by
  dsimp only
  let T := (wielandCircleFunctor 2).obj ⟨1⟩
  let f := (T.toSSetObjEquiv (op ⦋1⦌)).symm (ContinuousMap.const _ (0 : wielandCircle 2 1))
  let v : StdSimplex ℝ (Fin 2) := StdSimplex.single 0
  have hf : T.toSSetObjEquiv _ f v = (0 : wielandCircle 2 1) := by
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
    rfl
  obtain ⟨g₀, hg₀, -⟩ := wielandSingularCircleFunctor_proj_existsUnique_lift 2
    (by decide : 1 ≤ 2) f v 0 (by rw [map_zero, hf])
  have he : circleProjection (p := 2) (by decide : 1 ≤ 2) (circleTranslation 2 (2 : ZMod (2 ^ 2))) = 0 :=
    (translation_projection_eq_zero_iff (by decide : 1 ≤ 2) (2 : ZMod (2 ^ 2))).2 (by decide)
  obtain ⟨g₁, hg₁, -⟩ := wielandSingularCircleFunctor_proj_existsUnique_lift 2
    (by decide : 1 ≤ 2) f v (circleTranslation 2 (2 : ZMod (2 ^ 2))) (he.trans hf.symm)
  refine ⟨g₀, g₁, ?_, hg₀.2, hg₁.2⟩
  intro h
  have hzero : circleTranslation (p := 2) 2 (2 : ZMod (2 ^ 2)) = 0 := by
    exact hg₁.1.symm.trans (h ▸ hg₀.1)
  exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0)
    (circleTranslation_injective (p := 2) 2 (hzero.trans (map_zero _).symm))

end HigherToposTheory.Examples.WielandSingularCircleCover
