module

public import HigherToposTheory.Chapter7.WielandTranslationDefect

/-!
# Additivity of the translation defect

This lets us compute the defect of a corrected primitive by adding the
defects of the original primitive and the correction.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

private lemma coSum_interchange {X : SSet.{0}} {j : ℕ} (a b c d : X ⟶ C j) :
    coSum (coSum a b) (coSum c d) = coSum (coSum a c) (coSum b d) := by
  ext i x
  apply Subtype.ext
  exact add_add_add_comm (a.app i x).val (b.app i x).val (c.app i x).val (d.app i x).val

/-- The translation defect preserves sums of cochains. -/
theorem translationDefect_coSum {n j : ℕ} (v v₂ : C n ⊗ EM n ⟶ C j) :
    translationDefect (coSum v v₂) = coSum (translationDefect v) (translationDefect v₂) := by
  simp only [translationDefect, comp_coSum]
  exact (congrArg (fun a ↦ coSum a _) (coSum_interchange _ _ _ _)).trans
    (coSum_interchange _ _ _ _)

end HigherToposTheory.WielandTower
