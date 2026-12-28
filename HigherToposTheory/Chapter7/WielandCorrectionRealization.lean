module

public import HigherToposTheory.Chapter7.WielandCorrectionClass
public import HigherToposTheory.Chapter7.WielandSimultaneousCorrection

/-!
# Realizing simultaneous corrections on the mapping fiber

For HTT Warning 7.2.2.31, the extension test for the first syzygy detects
when the corrected coordinates can be chosen to commute with all squares
on pointed cohomology while keeping the prescribed upper maps.
-/

public section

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
local notation "A" => shiftedModule (pointedSquares x) t hy
local notation "d" => (fun j : Σ k, M.grade k => Sigma.fst j)

/-- A square-compatible family with the prescribed relative actions exists
exactly when the relation values lift through the projection by a single
map from the free cover. Only grades at or above the shift need representatives. -/
theorem corrected_family_iff_extension (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (g : ∀ k, M.grade k → (Y ⟶ EM (k - t + 1)))
    (hg : ∀ k a, (g k a).app _ y = zeroVertex (ZMod 2) (k - t + 1))
    (hV : ∀ k a, ∀ e : t ≤ k, ∃ c : F ⟶ EM (k - t), ∃ hc : Corrected f x y hf (g k a) c,
      pointRep v c hc.1 = V k a e) :
    (∃ G : M.Hom B, ∀ k a, ∀ e : t ≤ k, ∃ b : F ⟶ EM (k - t),
      ∃ hb : Corrected f x y hf (g k a) b,
        RelativeAction f x y hf (k - t + 1) (g k a) b ∧ pointRep v b hb.1 = G.map k a e) ↔
    (∃ E : (freeCover M).Hom A, ∀ k z,
      (shiftedPullback π t hx hy).map k (E.map k ((kerIn (coverMap M)).map k z)) =
        (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z)) := by
  rw [← simultaneous_correction_iff π t hx hy M V]
  refine exists_congr fun G => forall_congr' fun k => forall_congr' fun a =>
    forall_congr' fun e => ?_
  obtain ⟨c, hc, hclass⟩ := hV k a e
  have h := corrected_class_iff f x y hf (hg k a) hc (G.map k a e)
  rw [hclass] at h
  exact h

end HigherToposTheory.WielandTower
