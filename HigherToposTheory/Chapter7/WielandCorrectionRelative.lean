module
public import HigherToposTheory.Chapter7.WielandCorrectionBase

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- Changing the contraction preserves the prescribed action on every relative loop family. -/
theorem Corrected.relative {m : ℕ} {g : Y ⟶ EM (m+1)}
    {c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM m}
    (a : Corrected f x y hf g c) (hg : g.app _ y = zeroVertex (ZMod 2) (m+1)) :
    RelativeAction f x y hf (m+1) g c := by
  -- The stored contraction already vanishes over x.
  have _ := hg
  obtain ⟨hc, K, hK, hd⟩ := a
  refine @relativeAction_of_desuspends _ _ f x y hf (m+1) g c hc _ hd ?_
  have e : (SSet.const x : loopFiber y ⟶ X) ▷ Δ[1] =
      snd _ _ ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) := by
    ext <;> simp
  rw [comp_emAdd, loopInclusion_fiberEval_assoc, ← Category.assoc,
    ← comp_whiskerRight, loopInclusion_proj, e, Category.assoc, hK.2.2, comp_emZero,
    emAdd_emZero]

end HigherToposTheory.WielandTower.AdditiveAttachment
