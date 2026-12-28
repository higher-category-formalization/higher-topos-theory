module

public import HigherToposTheory.Chapter7.WielandTranslationObstruction

/-!
# Low-dimensional simplices of the translation domain
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- One degree below the cochain degree, the cochain and both translations are unique. -/
theorem translation_subsingleton (n : ℕ) :
    Subsingleton (((cochains (ZMod 2) (n + 1) ⊗ EM (n + 1)) ⊗ EM (n + 1)) _⦋n⦌) := by
  have hc := subsingleton_cochains_obj (A := ZMod 2) (Nat.lt_succ_self n)
  have he := subsingleton_cocycles_obj (A := ZMod 2) (Nat.lt_succ_self n)
  exact ⟨fun _ _ ↦ Prod.ext (Prod.ext (hc.elim _ _) (he.elim _ _)) (he.elim _ _)⟩

end HigherToposTheory.WielandTower
