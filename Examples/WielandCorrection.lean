module

import HigherToposTheory.Chapter7.WielandCorrectionApplication

/-! A zero upper coordinate admits the nonzero fiber projection as a correction.
In degree zero, additivity forces even the representative at zero to change. -/

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

example :
    let z := zeroVertex (ZMod 2) 0
    let p : EM 0 ⟶ EM 0 := emZero 0
    let v := fiberPoint p z z rfl
    let r := fiberProj p z (pathStart _) (pathEnd _)
    let F := fiberOf p z (pathStart _) (pathEnd _)
    let adjusted := fun c : ZMod 2 → (F ⟶ EM 0) =>
      ∃ hc : ∀ i, Corrected p z z rfl (emZero 1) (c i),
        (∀ i, RelativeAction p z z rfl 1 (emZero 1) (c i)) ∧
        ∀ i j, pointRep v (c (i + j)) (hc _).1 =
          pointRep v (c i) (hc _).1 + pointRep v (c j) (hc _).1
    Corrected p z z rfl (emZero 1) r ∧ (∃ c, adjusted c) ∧
      ∀ c, adjusted c → c 0 = emZero 0 ∧ c 0 ≠ r := by
  intro z p v r F adjusted
  obtain ⟨hr, hne⟩ := moving_correction
  refine ⟨hr, ?_, ?_⟩
  · exact exists_additive p z z rfl (m := 0) (fun _ : ZMod 2 => emZero 1)
      (fun _ => rfl) (fun _ => by rw [comp_emZero]; exact .refl _ _)
      (fun _ _ => by rw [pointRep_zero, add_zero])
  · rintro c ⟨hc, _, hadd⟩
    have h := hadd 0 0
    rw [zero_add] at h
    have hz : pointRep v (c 0) (hc 0).1 = 0 :=
      add_left_cancel (h.symm.trans (add_zero _).symm)
    have he := (pointRep_eq_zero_iff v _ _).mp hz
    refine ⟨(relCylinder_em_zero_iff _ _ _).mp he, fun e => hne ?_⟩
    rwa [e] at he

end HigherToposTheory.WielandTower.AdditiveAttachment
