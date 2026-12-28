module

public import HigherToposTheory.Chapter7.WielandCochainDifference

/-!
# Equal translation differences and invariant sums

Two mod-two cochain operations have the same difference under every cocycle
translation precisely when their sum is unchanged by those translations.
-/

@[expose] public noncomputable section

open CategoryTheory SSet CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {T : SSet.{0}} {n k : ℕ}

private lemma eq_iff_coSum_zero (a b : T ⟶ cochains (ZMod 2) k) :
    a = b ↔ coSum a b = coZero k := by
  refine ⟨fun h ↦ h ▸ coSum_self _, fun h ↦ ?_⟩
  calc
    a = coSum (coSum a b) b := by
      ext i x
      apply Subtype.ext
      change (a.app i x).val = (a.app i x).val + (b.app i x).val + (b.app i x).val
      rw [add_assoc]
      funext α
      simp only [Pi.add_apply, zmod2_add_self, add_zero]
    _ = b := by rw [h, coZero_coSum]

private lemma coSum_exchange (a b c d : T ⟶ cochains (ZMod 2) k) :
    coSum a b = coSum c d ↔ coSum a c = coSum b d := by
  rw [eq_iff_coSum_zero, eq_iff_coSum_zero (coSum a c)]
  suffices coSum (coSum a b) (coSum c d) = coSum (coSum a c) (coSum b d) by rw [this]
  ext i x
  apply Subtype.ext
  exact add_add_add_comm (a.app i x).val (b.app i x).val (c.app i x).val (d.app i x).val

/-- Equality of universal differences detects invariance of the sum on every test space. -/
theorem difference_eq_iff_sum_invariant
    (a b : cochains (ZMod 2) n ⟶ cochains (ZMod 2) k) :
    coDifference a (fst _ _) (snd _ _) = coDifference b (fst _ _) (snd _ _) ↔
      ∀ (T : SSet.{0}) (x : T ⟶ cochains (ZMod 2) n) (c : T ⟶ EM n),
        coSum x (c ≫ (cocycles (ZMod 2) n).ι) ≫ coSum a b = x ≫ coSum a b := by
  constructor
  · intro h T x c
    have e := congrArg (fun u ↦ lift x c ≫ u) h
    rw [comp_coDifference, comp_coDifference, lift_fst, lift_snd] at e
    rw [comp_coSum, comp_coSum, coSum_exchange]
    exact e
  · intro h
    rw [coDifference, coDifference, coSum_exchange]
    exact h _ (fst _ _) (snd _ _)

end HigherToposTheory.WielandTower
