module

public import HigherToposTheory.Chapter7.WielandShiftedRelations
public import HigherToposTheory.Chapter7.WielandComparisonComposite
import HigherToposTheory.Chapter7.WielandComparisonNormalize
import HigherToposTheory.Chapter7.WielandComparisonSection
import HigherToposTheory.Chapter7.WielandComparisonShift
import HigherToposTheory.Chapter7.WielandComparisonRealize

/-!
# Simultaneous correction by comparison with the original target

For HTT Warning 7.2.2.31, the kernel condition in
[Miller (1.6)](https://math.mit.edu/~hrm/papers/massey-peterson.pdf#page=5)
and surjectivity of comparison identify the base image with target cohomology.
Subtracting the component in this image kills every square defect at once.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open AdditiveAttachment SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule) (hy : (pointedSquares y).Adem)
    (hv : (pointedSquares (fiberPoint f x y hf)).Adem) (hx : (pointedSquares x).Adem)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) v x (fiberProj_fiberPoint f x y hf)
local notation "p" => shiftedPullback π (t + 1) hv hx
local notation "B" => shiftedModule (pointedSquares v) (t + 1) hv

include hx in
/-- Choose all corrected representatives compatibly with squares and make their
classes vanish under comparison with the original target. -/
theorem target_comparison {Z : SSet.{0}} (z : Z _⦋0⦌) (hz : (pointedSquares z).Adem)
    (j : PMap z v)
    (hsur : ∀ n, Function.Surjective (pointPullLinear (j.comp π (by simp)) n))
    (hker : ∀ n, LinearMap.ker (pointPullLinear (j.comp π (by simp)) n) =
      LinearMap.ker (pointPullLinear π n))
    (A : M.Hom (shiftedModule (pointedSquares y) t hy))
    (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (g : ∀ k, M.grade k → (Y ⟶ EM (k - (t + 1) + 1)))
    (hg : ∀ k a, (g k a).app _ y = zeroVertex (ZMod 2) _)
    (hu : ∀ k a, ∀ _e : t + 1 ≤ k, pointRep y (g k a) (hg k a) =
      cast (congrArg (PointH y) (show k - t = k - (t + 1) + 1 by omega))
        (A.map k a (by omega)))
    (hV : ∀ k a, ∀ e : t + 1 ≤ k, ∃ c : F ⟶ EM (k - (t + 1)),
      ∃ hc : Corrected f x y hf (g k a) c, pointRep v c hc.1 = V k a e) :
    ∃ G : M.Hom B, ∀ k a, ∀ e : t + 1 ≤ k, ∃ b : F ⟶ EM (k - (t + 1)),
      ∃ hb : Corrected f x y hf (g k a) b,
        RelativeAction f x y hf (k - (t + 1) + 1) (g k a) b ∧
          pointRep v b hb.1 = G.map k a e ∧
          pointPullLinear j (k - (t + 1)) (pointRep v b hb.1) = 0 := by
  have hr := corrected_relations_in_range f x y hf t M hy hv hx A V (by
    intro k a e
    obtain ⟨c, hc, he⟩ := hV k a e
    exact ⟨g k a, c, hg k a, hc, hu k a e, he⟩)
  obtain ⟨hs, hk⟩ := comparison_of_comp π j hsur hker
  obtain ⟨hs', hk'⟩ := comparison_shift π j (t + 1) hx hv hz hs hk
  let r := shiftedPullback j (t + 1) hz hv
  obtain ⟨S, hfix, hsec, hmem⟩ := comparison_section p r hs' hk'
  obtain ⟨G, hG⟩ := comparison_normalize p r S hfix hsec hmem V
    ((square_defect_iff_kernel p V).mpr
      (fun k z' => (shiftedPullback_range_iff π (t + 1) hv hx k _).mpr (hr k z')))
  exact ⟨G, comparison_realize f x y hf (t + 1) hv hx M V g hg hV j hz G hG⟩

end HigherToposTheory.WielandTower
