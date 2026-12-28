module

public import HigherToposTheory.Chapter7.WielandEMEvaluation

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.TwoWitness

open SimplicialEilenbergMacLane

/-- A degree-two simplex with unit evaluation for the two coordinate witnesses. -/
public theorem exists_top : ∃ u : (EM 2) _⦋2⦌, emEval (𝟙 (EM 2)) u = 1 := by
  classical
  let c : (cochains (ZMod 2) 2) _⦋2⦌ :=
    ⟨fun α ↦ if Mono α then 1 else 0, fun α hα ↦ by simp [hα]⟩
  refine ⟨⟨c, ?_⟩, ?_⟩
  · -- Every normalized 3-cochain on the 2-simplex vanishes.
    have := subsingleton_cochains_obj (A := ZMod 2) (show 2 < 3 by decide)
    exact congrArg Subtype.val (Subsingleton.elim ((coboundary (ZMod 2) 2).app _ c)
      (⟨0, fun _ _ ↦ rfl⟩ : (cochains (ZMod 2) 3) _⦋2⦌))
  · change c.val (𝟙 ⦋2⦌) = 1
    exact ite_eq_left (inferInstance : Mono (𝟙 ⦋2⦌))

end HigherToposTheory.WielandTower.TwoWitness
