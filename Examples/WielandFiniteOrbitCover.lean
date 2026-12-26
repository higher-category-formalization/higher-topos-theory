module

import HigherToposTheory.Chapter7.WielandFiniteOrbitCover

/-! Exact-period orbit refinement distinguishes a collapsing quotient from a
moving translation. The orbit-indexed cover of the empty action has no legs. -/

open CategoryTheory Function
open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheoryExamples.WielandFiniteOrbitCover

noncomputable section

private abbrev O (n : ℕ) := (orbitActions 2).obj ⟨n⟩

/-- Every injective refinement of the level-one projection to a singleton has
level zero. In particular the point-hitting map itself cannot be substituted
for the monic branch. -/
example : ∃ (m : ℕ) (h : m ≤ 1) (i : O m ⟶ O 0),
    Injective i.hom.hom ∧ (orbitActions 2).map (proj h) ≫ i =
      (orbitActions 2).map (proj (Nat.zero_le 1)) ∧ m = 0 := by
  obtain ⟨m, h, i, hi, hf⟩ := exists_injective_orbit_factor 2
    ((orbitActions 2).map (proj (Nat.zero_le 1)))
  refine ⟨m, h, i, hi, hf, ?_⟩
  by_contra hn
  have hm : m = 1 := by omega
  subst m
  have : Subsingleton (ZMod (2 ^ 0)) := by rw [pow_zero]; infer_instance
  have eq : i.hom.hom (0 : ZMod (2 ^ 1)) = i.hom.hom (1 : ZMod (2 ^ 1)) :=
    Subsingleton.elim (α := ZMod (2 ^ 0)) _ _
  exact (by decide : (0 : ZMod (2 ^ 1)) ≠ 1) (hi eq)

/-- Translation by one retains the whole two-point orbit, with the original
nonidentity value after the projection. -/
example : ∃ (m : ℕ) (h : m ≤ 1) (i : O m ⟶ O 1), Injective i.hom.hom ∧ m = 1 ∧
    i.hom.hom ((proj (p := 2) h).toFun 0) = (1 : ZMod (2 ^ 1)) := by
  let t := translate (p := 2) 1 1
  obtain ⟨m, h, i, hi, hf⟩ := exists_injective_orbit_factor 2 ((orbitActions 2).map t)
  have hm : 1 ≤ m := le_of_hom ((orbitActionsFullyFaithful 2).preimage i)
  refine ⟨m, h, i, hi, le_antisymm h hm, ?_⟩
  have he := congrArg (fun f : O 1 ⟶ O 1 ↦ f.hom.hom (0 : ZMod (2 ^ 1))) hf
  exact he.trans (translate_zero_apply 1 1)

/-- There are no orbit classes over the empty small-site action. -/
example (p : ℕ) [Fact p.Prime] :
    letI : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
    IsEmpty (finiteOrbitIndex p ((finiteSiteEquiv p).inverse.obj
      (asFiniteAction p (trivialContinuousZpSet p Empty)))) := by
  let : Fintype (trivialContinuousZpSet p Empty).carrier := inferInstanceAs (Fintype Empty)
  let T := asFiniteAction p (trivialContinuousZpSet p Empty)
  refine ⟨fun c ↦ ?_⟩
  induction c using Quotient.inductionOn with
  | h x => exact Empty.elim ((finiteSiteEquiv p).counitIso.hom.app T |>.hom.hom x)

end
end HigherToposTheoryExamples.WielandFiniteOrbitCover
