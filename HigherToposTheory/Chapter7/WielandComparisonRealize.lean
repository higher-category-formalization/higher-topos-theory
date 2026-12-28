module

public import HigherToposTheory.Chapter7.WielandCorrectionClass
public import HigherToposTheory.Chapter7.WielandShiftedPullback

/-!
# Realizing a corrected family that vanishes on the original target

For HTT Warning 7.2.2.31, realize the family selected by comparison on the
mapping fiber while retaining its prescribed relative actions.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) v x (fiberProj_fiberPoint f x y hf)

variable (t : ℕ) (hx : (pointedSquares (fiberPoint f x y hf)).Adem) (hy : (pointedSquares x).Adem)
    (M : UnstableModule)

local notation "B" => shiftedModule (pointedSquares v) t hx

/-- In each visible grade the chosen class has a corrected representative
whose pointed class pulls back to zero along the comparison map. -/
theorem comparison_realize (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (g : ∀ k, M.grade k → (Y ⟶ EM (k - t + 1)))
    (hg : ∀ k a, (g k a).app _ y = zeroVertex (ZMod 2) (k - t + 1))
    (hV : ∀ k a, ∀ e : t ≤ k, ∃ c : F ⟶ EM (k - t), ∃ hc : Corrected f x y hf (g k a) c,
      pointRep v c hc.1 = V k a e)
    {Z : SSet.{0}} {z : Z _⦋0⦌} (j : PMap z v) (hz : (pointedSquares z).Adem) (G : M.Hom B)
    (hG : ∀ k a, V k a - G.map k a ∈ LinearMap.range ((shiftedPullback π t hx hy).map k) ∧
      (shiftedPullback j t hz hx).map k (G.map k a) = 0) :
    ∀ k a, ∀ e : t ≤ k, ∃ b : F ⟶ EM (k - t), ∃ hb : Corrected f x y hf (g k a) b,
      RelativeAction f x y hf (k - t + 1) (g k a) b ∧ pointRep v b hb.1 = G.map k a e ∧
      pointPullLinear j (k - t) (pointRep v b hb.1) = 0 := by
  intro k a e
  obtain ⟨c, hc, hclass⟩ := hV k a e
  obtain ⟨hrange, hzero⟩ := hG k a
  have h := corrected_class_iff f x y hf (hg k a) hc (G.map k a e)
  rw [hclass] at h
  obtain ⟨b, hb, hrel, heq⟩ := h.mpr ((shiftedPullback_range_iff π t hx hy k _).mp hrange e)
  refine ⟨b, hb, hrel, heq, ?_⟩
  rw [heq, ← shiftedPullback_apply j t hz hx k (G.map k a) e, hzero]
  rfl

end HigherToposTheory.WielandTower
