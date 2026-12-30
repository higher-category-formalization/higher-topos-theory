module

import HigherToposTheory.Chapter7.WielandPowerAttachmentOrder

/-!
Narrow import regression test for `HigherToposTheory.Chapter7.WielandPowerAttachmentOrder`.
Verifies that importing only this module suffices for name resolution, universe-polymorphic
elaboration of `emRealizationHomotopyGroupEquiv`, and concrete cardinality/order checks without
`HigherToposTheory`.
-/

open CategoryTheory Simplicial SSet HigherToposTheory HigherToposTheory.WielandPowerAttachment
open scoped Topology

universe u

section

example : List Lean.Name := [
  ``emRealizationHomotopyGroupEquiv,
  ``emRealizationHomotopyGroupEquiv_one,
  ``emRealizationPi2Equiv,
  ``emRealizationPi2Equiv_one,
  ``bottomClass_ne_one,
  ``bottomClass_orderOf_of_prime,
  ``bottomClass_two_orderOf]

-- Check universe-polymorphic elaboration of `emRealizationHomotopyGroupEquiv` on a nontrivial group.
example (n : ℕ) :
    emRealizationHomotopyGroupEquiv (AddCommGrpCat.of (ULift.{u} (ZMod 5))) n
      (Multiplicative.ofAdd (ULift.up (1 : ZMod 5))) ≠ 1 := by
  intro h
  have h1 := (emRealizationHomotopyGroupEquiv (AddCommGrpCat.of (ULift.{u} (ZMod 5))) n).injective
    (h.trans (emRealizationHomotopyGroupEquiv_one _ n).symm)
  have h10 : (1 : ZMod 5) = 0 := congrArg ULift.down h1
  exact (by decide : (1 : ZMod 5) ≠ 0) h10

-- Check concrete cardinality transport across `emRealizationPi2Equiv 5` with only this import.
example :
    let T := |(ClassicalSheafCohomologyComplete.emKanSpace (AddCommGrpCat.of (ZMod 5)) 2).obj|
    let t₀ : T := realizedVertex (0 : (ClassicalSheafCohomologyComplete.emKanSpace
      (AddCommGrpCat.of (ZMod 5)) 2).obj _⦋0⦌)
    ∃ (inst : Fintype (π_ 2 T t₀)), @Fintype.card (π_ 2 T t₀) inst = 5 := by
  let e := emRealizationPi2Equiv 5
  refine ⟨Fintype.ofEquiv (Multiplicative (ZMod 5)) e, ?_⟩
  let : Fintype _ := Fintype.ofEquiv (Multiplicative (ZMod 5)) e
  rw [Fintype.card_congr e.symm, Fintype.card_congr Multiplicative.toAdd]
  exact ZMod.card 5

end
