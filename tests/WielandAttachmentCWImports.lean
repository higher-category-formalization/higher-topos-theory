module

import HigherToposTheory.Chapter7.WielandAttachmentCW

/-! Count all cells of the actual CW structure, independently of the attaching map. -/

open HigherToposTheory.SphereAttachment HigherToposTheory.SphereAttachmentCW

private def tag : (Σ n, Cell n) → Fin 3
  | ⟨_, .point⟩ => 0
  | ⟨_, .face⟩ => 1
  | ⟨_, .solid⟩ => 2

private theorem tag_bijective : Function.Bijective tag := by
  constructor
  · rintro ⟨_,i⟩ ⟨_,j⟩ h
    cases i <;> cases j <;> simp_all [tag]
  · intro i
    fin_cases i
    · exact ⟨⟨_, .point⟩, rfl⟩
    · exact ⟨⟨_, .face⟩, rfl⟩
    · exact ⟨⟨_, .solid⟩, rfl⟩

example (d : C(Sphere, Sphere)) : Nat.card (Σ n, (structureOn d).cell n) = 3 := by
  let e := (Equiv.sigmaCongrRight (indexEquiv d)).symm.trans (Equiv.ofBijective tag tag_bijective)
  exact (Nat.card_congr e).trans (Nat.card_fin 3)
