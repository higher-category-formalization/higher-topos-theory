module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction
public import HigherToposTheory.Chapter7.WielandMixedBottom
public import HigherToposTheory.Chapter7.WielandObstructionAxes
public import HigherToposTheory.Chapter7.WielandObstructionClosed
public import HigherToposTheory.Chapter7.WielandObstructionEvaluation
public import HigherToposTheory.Chapter7.WielandTranslationSubsingleton

/-!
# Coherence in the bottom positive degree

The obstruction is a closed cochain on a product. Reduction makes it vanish
on both axes, and neither factor has nontrivial simplices below degree `n`.
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

local notation "C" => cochains (ZMod 2)
local notation "D" => coboundaryToCocycles (ZMod 2)

/-- A reduced primitive of the translation defect in degree `n > 0` is coherent. -/
theorem coherent_of_reduced_primitive {n : ℕ} (hn : 0 < n)
    (v : C n ⊗ EM n ⟶ C (n + 1)) (w : (C n ⊗ EM n) ⊗ EM n ⟶ C n)
    (hw : w ≫ D n ≫ (cocycles (ZMod 2) (n + 1)).ι = translationDefect v)
    (hr : ReducedTranslation w) : CoherentTranslation w := by
  obtain _ | n := n
  · exact (Nat.lt_irrefl 0 hn).elim
  apply (coherent_iff_obstruction_zero w).mpr
  obtain ⟨h₁, h₂⟩ := obstruction_axes w hr
  let z := zeroVertex (ZMod 2) (n + 1)
  exact mixed_bottom_zero n (translation_subsingleton n)
    (subsingleton_cocycles_obj (Nat.lt_succ_self n)) ((z.val, z), z) z
    (translationObstruction w) (translationObstruction_closed v w hw) h₁ h₂

end HigherToposTheory.WielandTower
