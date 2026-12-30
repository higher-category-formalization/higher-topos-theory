module

import HigherToposTheory.Chapter7.WielandCoveringSieveCofinality

/-! A principal 2-adic cover has a genuine nontrivial pair of lifts, and its
minimal generating level cannot be lowered. -/

noncomputable section

open CategoryTheory HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.WielandCoveringSieveCofinality

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The projection from level 3 lies in the sieve generated at level 2,
but the identity at level 1 does not. -/
example :
    let S := Sieve.generate (Presieve.singleton (proj (p := 2) (by decide : 1 ≤ 2)))
    S (proj (p := 2) (by decide : 1 ≤ 3)) ∧ ¬ S (𝟙 (⟨1⟩ : WielandObj 2)) := by
  dsimp only
  exact ⟨(mem_principalCover_iff (by decide : 1 ≤ 2) (proj (p := 2) (by decide : 1 ≤ 3))).2 (by decide),
    fun he => (by decide : ¬ 2 ≤ 1) ((mem_principalCover_iff (by decide : 1 ≤ 2)
      (𝟙 (⟨1⟩ : WielandObj 2))).1 he)⟩

/-- The projection onto the quotient of order two has two distinct lifts from
the quotient of order eight through the canonical quotient of order four. -/
example : ∃ f g : (⟨3⟩ : WielandObj 2) ⟶ ⟨2⟩, f ≠ g ∧
    f ≫ proj (by decide : 1 ≤ 2) = proj (by decide : 1 ≤ 3) ∧
    g ≫ proj (by decide : 1 ≤ 2) = proj (by decide : 1 ≤ 3) := by
  let f := proj (p := 2) (by decide : 2 ≤ 3)
  let g := f ≫ translate (p := 2) 2 (2 : ZMod (2 ^ 2))
  refine ⟨f, g, ?_, proj_comp _ _, ?_⟩
  · intro he
    have h0 := congrArg (fun a : (⟨3⟩ : WielandObj 2) ⟶ ⟨2⟩ => a.toFun 0) he
    simp [f, g] at h0
    exact (by decide : (0 : ZMod (2 ^ 2)) ≠ 2) h0
  · change (f ≫ translate (p := 2) 2 (2 : ZMod (2 ^ 2))) ≫ proj (by decide : 1 ≤ 2) = _
    rw [Category.assoc, translate_comp_proj_eq_proj _ (by decide :
      ZMod.castHom (pow_dvd_pow 2 (by decide : 1 ≤ 2)) (ZMod (2 ^ 1)) 2 = 0)]
    exact proj_comp _ _

end HigherToposTheory.Examples.WielandCoveringSieveCofinality
