module

public import HigherToposTheory.Chapter7.WielandDefectEvaluation
public import HigherToposTheory.Chapter7.WielandShiftCoAction

/-!
# Coherence of the translation defect

For HTT Warning 7.2.2.31, the two ways to compose three translations
give the same sum of defects. Each internal edge occurs twice and cancels.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)

/-- Every translation defect satisfies the degree-two cocycle identity. -/
theorem coherent_translationDefect {n j : ℕ} (v : C n ⊗ EM n ⟶ C j) :
    CoherentTranslation (translationDefect v) := by
  intro x c d e
  have hsum : (cycleSum n).app _ ((cycleSum n).app _ (c, d), e) =
      (cycleSum n).app _ (c, (cycleSum n).app _ (d, e)) :=
    Subtype.ext (Subtype.ext (add_assoc c.val.val d.val.val e.val.val))
  rw [nc_translationDefect, nc_translationDefect, nc_translationDefect, nc_translationDefect,
    shiftCo_assoc, hsum]
  have cancel (a b p t u q : ZMod 2) :
      a + b + p + (p + t + u) = b + t + q + (a + q + u) := by
    rw [add_assoc p t u, add_assoc (a + b) p, CharTwo.add_cancel_left,
      add_assoc (b + t) q, add_assoc a q u, add_left_comm a q u,
      CharTwo.add_cancel_left]
    ac_rfl
  exact cancel _ _ _ _ _ _

end HigherToposTheory.WielandTower
