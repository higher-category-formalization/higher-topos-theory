module

import HigherToposTheory.Chapter7.WielandSingularHomotopyQuotient

/-! In the degree-two period cover, a nonidentity translation gives an arrow
between distinct singular vertices in the actual action groupoid. -/

noncomputable section

open CategoryTheory Opposite SSet HigherToposTheory.WielandProfiniteSite
open scoped Simplicial

namespace HigherToposTheory.Examples.WielandSingularHomotopyQuotient

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] singularCoverMulAction

/-- Translation by 2 has a nonidentity arrow label, and the original orbit
functor sends its endpoints to the same smaller-circle singular vertex. -/
example : ∃ (x y : singularCoverActionCategory 2 (by decide : 1 ≤ 2) (op ⦋0⦌)) (f : x ⟶ y),
    x ≠ y ∧ (show singularCoverGroup 2 (by decide : 1 ≤ 2) from f.hom) ≠ 1 ∧
    (singularCoverOrbitFunctor 2 (by decide : 1 ≤ 2) (op ⦋0⦌)).obj x =
      (singularCoverOrbitFunctor 2 (by decide : 1 ≤ 2) (op ⦋0⦌)).obj y := by
  let E := (wielandCircleFunctor 2).obj ⟨2⟩
  let a : singularCoverGroup 2 (by decide : 1 ≤ 2) := Multiplicative.ofAdd ⟨2, by decide⟩
  let z : (wielandSingularCircleFunctor 2).obj ⟨2⟩ _⦋0⦌ := (E.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ (0 : wielandCircle 2 2))
  let x : singularCoverActionCategory 2 (by decide : 1 ≤ 2) (op ⦋0⦌) :=
    (ActionCategory.objEquiv _ _) z
  let y : singularCoverActionCategory 2 (by decide : 1 ≤ 2) (op ⦋0⦌) :=
    (ActionCategory.objEquiv _ _) (a • z)
  let f : x ⟶ y := Functor.Elements.homMk a rfl
  have ha : a ≠ 1 := by
    intro he
    have hz : (2 : ZMod (2 ^ 2)) = 0 := congrArg (fun b : singularCoverGroup 2
      (by decide : 1 ≤ 2) => b.toAdd.val) he
    exact (by decide : (2 : ZMod (2 ^ 2)) ≠ 0) hz
  refine ⟨x, y, f, ?_, ha, ?_⟩
  · intro he
    have he' : a • z = z := (congrArg ActionCategory.back he).symm
    obtain ⟨b, hb, hu⟩ := (singularCover_proj_eq_iff_existsUnique_smul 2
      (by decide : 1 ≤ 2) (op ⦋0⦌) z z).1 rfl
    exact ha ((hu a he').trans (hu 1 (one_smul _ _)).symm)
  · exact Discrete.eq_of_hom ((singularCoverOrbitFunctor 2
      (by decide : 1 ≤ 2) (op ⦋0⦌)).map f) |> congrArg Discrete.mk

end HigherToposTheory.Examples.WielandSingularHomotopyQuotient
