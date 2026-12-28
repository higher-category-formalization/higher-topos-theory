module

public import HigherToposTheory.Chapter7.WielandRelationObstruction
public import HigherToposTheory.Chapter7.WielandCorrectionRealization
public import HigherToposTheory.Chapter7.WielandShiftedRelations

/-!
# The relation cocycle of corrected coordinates

In the mapping fiber for HTT Warning 7.2.2.31, an upper morphism gives a
cocycle in the image of shifted base pullback. Its boundary test keeps the
specified upper maps and the required relative actions.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule) (s : ℕ) (hy : (pointedSquares y).Adem)
    (hv : (pointedSquares (fiberPoint f x y hf)).Adem) (hx : (pointedSquares x).Adem)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) v x (fiberProj_fiberPoint f x y hf)
local notation "p" => shiftedPullback π (t + 1) hv hx
local notation "B" => shiftedModule (pointedSquares v) (t + 1) hv
local notation "U" => syzygy M s
local notation "R" => projectiveResolution M
local notation "d" => (fun j : Σ k, (U).grade k => Sigma.fst j)

/-- The obstruction lies in degree one above the syzygy index of the input. -/
theorem corrected_obstruction
    (A : (U).Hom (shiftedModule (pointedSquares y) t hy))
    (V : ∀ k, (U).grade k →ₗ[ZMod 2] (B).grade k)
    (g : ∀ k, (U).grade k → (Y ⟶ EM (k - (t + 1) + 1)))
    (hg : ∀ k a, (g k a).app _ y = zeroVertex (ZMod 2) _)
    (hu : ∀ k a, ∀ _e : t + 1 ≤ k, pointRep y (g k a) (hg k a) =
      cast (congrArg (PointH y) (show k - t = k - (t + 1) + 1 by omega))
        (A.map k a (by omega)))
    (hV : ∀ k a, ∀ e : t + 1 ≤ k, ∃ c : F ⟶ EM (k - (t + 1)),
      ∃ hc : Corrected f x y hf (g k a) c, pointRep v c hc.1 = V k a e) :
    ∃ C : ((R).P (s + 1)).Hom (kerObj (quotientMap p)),
      (∀ k z, (kerIn (quotientMap p)).map k (C.map k z) =
        (freeLift d B (fun j => V j.1 j.2)).map k (((R).d s).map k z)) ∧
      (R).Cycle (s + 1) C ∧
      ((R).Boundary (s + 1) C ↔
        ∃ G : (U).Hom B, ∀ k a, ∀ e : t + 1 ≤ k, ∃ b : F ⟶ EM (k - (t + 1)),
          ∃ hb : Corrected f x y hf (g k a) b,
            RelativeAction f x y hf (k - (t + 1) + 1) (g k a) b ∧
              pointRep v b hb.1 = G.map k a e) := by
  have hr := corrected_relations_in_range f x y hf t U hy hv hx A V (by
    intro k a e
    obtain ⟨c, hc, he⟩ := hV k a e
    exact ⟨g k a, c, hg k a, hc, hu k a e, he⟩)
  obtain ⟨C, hC, hz, he⟩ := relation_obstruction M s p (freeLift d B (fun j => V j.1 j.2))
    (fun k z => (shiftedPullback_range_iff π (t + 1) hv hx k _).mpr (hr k z))
  exact ⟨C, hC, hz, he.trans
    (corrected_family_iff_extension f x y hf (t + 1) hv hx U V g hg hV).symm⟩

end HigherToposTheory.WielandTower
