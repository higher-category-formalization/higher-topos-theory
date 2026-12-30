module

import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation

open CategoryTheory SSet
open HigherToposTheory.HomotopyCategorySheaves
open HigherToposTheory.OrdinarySiteInternalTruncation
open HigherToposTheory.WielandProfiniteSite

namespace HigherToposTheory.Examples.OrdinarySiteInternalTruncation

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The realized quotient action is genuinely nontrivial: addition by `1` interchanges the two
residues at the zero point, which transports to its representative under either equivalence. -/
private theorem exists_nontrivial_action {C : Type*} [Category C]
    (e : C ≌ ContinuousZpSet.{0} 2) :
    ∃ F : C, Nonempty (e.functor.obj F ≅ quotientContinuousZpSet 2 1) ∧
      ∃ x y : (e.functor.obj F).carrier, x ≠ y ∧ (1 : ℤ_[2]) +ᵥ x = y := by
  let Q := quotientContinuousZpSet 2 1
  let F := e.inverse.obj Q
  let i := e.counitIso.app Q
  let x : Q.carrier := (0 : ZMod (2 ^ 1))
  let y : Q.carrier := (1 : ZMod (2 ^ 1))
  have hxy : x ≠ y := by
    change (0 : ZMod (2 ^ 1)) ≠ 1
    decide
  have hAct : (1 : ℤ_[2]) +ᵥ x = y := by
    change PadicInt.toZModPow 1 (1 : ℤ_[2]) + 0 = 1
    simp
  refine ⟨F, ⟨i⟩, i.inv.toFun x, i.inv.toFun y, ?_, ?_⟩
  · intro h
    have left (z : Q.carrier) : i.hom.toFun (i.inv.toFun z) = z :=
      congrArg (fun g : Q ⟶ Q ↦ g.toFun z) i.inv_hom_id
    exact hxy ((left x).symm.trans ((congrArg i.hom.toFun h).trans (left y)))
  · rw [← i.inv.map_vadd', hAct]

/-- An actual ambient zero-truncated Wieland local presheaf represents the nontrivial
continuous action on `ℤ/2ℤ`, with translation by one acting nontrivially. -/
example : ∃ F : WielandAmbient 2,
    Nonempty ((wielandAmbientEquivalence 2).functor.obj F ≅ quotientContinuousZpSet 2 1) ∧
      ∃ x y : ((wielandAmbientEquivalence 2).functor.obj F).carrier,
        x ≠ y ∧ (1 : ℤ_[2]) +ᵥ x = y :=
  exists_nontrivial_action (wielandAmbientEquivalence 2)

/-- If the actual Wieland site has the sheaf-topos structure, an internally zero-truncated
sheaf also realizes that genuine quotient action in its ordinary underlying category. -/
example (h : IsSheafTopos (wielandInfinityTopology 2)) :
    ∃ F : (truncatedObjects 0 (wielandInfinitySheaves 2 : SSet.{1}) : SSet.{1}).HomotopyCategory,
      Nonempty ((wielandInternalEquivalence 2 h).functor.obj F ≅ quotientContinuousZpSet 2 1) ∧
      ∃ x y : ((wielandInternalEquivalence 2 h).functor.obj F).carrier,
        x ≠ y ∧ (1 : ℤ_[2]) +ᵥ x = y :=
  exists_nontrivial_action (wielandInternalEquivalence 2 h)

end

end HigherToposTheory.Examples.OrdinarySiteInternalTruncation
