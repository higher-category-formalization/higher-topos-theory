module

public import HigherToposTheory.Chapter7.WielandInitialComparison
public import HigherToposTheory.Chapter7.WielandShiftedPullback
import HigherToposTheory.Chapter7.WielandEvaluationRestriction
import HigherToposTheory.Chapter7.WielandAugmentationDescent
import HigherToposTheory.Chapter7.WielandAugmentationImage
import HigherToposTheory.Chapter7.WielandFiberCoordinateZero
import HigherToposTheory.Chapter7.WielandStrictRestriction
import HigherToposTheory.Chapter7.WielandKernelUnshift

/-!
# The kernel on the first evaluated free module

For HTT Warning 7.2.2.31 the first attachment makes the evaluated kernel
vectors zero on the first fiber. Restriction along the comparison lift detects
the remaining evaluated classes. The full kernel condition asks whether
these classes exhaust the image from the zeroth product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} (z : Z _⦋0⦌) (M : UnstableModule) (t : ℕ)

local notation "d" => coverDegrees M 0
local notation "D" => (fun i => d i - t)
local notation "F" => (fun i => coverDegrees M 1 i - t)
local notation "y" => gemPoint D

variable (hz : (pointedSquares z).Adem) (hy : (pointedSquares (gemPoint (fun i => coverDegrees M 0 i - t))).Adem)
    (L : M.Hom (shiftedModule (pointedSquares z) t hz))
    (q : gem (fun i => coverDegrees M 0 i - t) ⟶ gem (fun i => coverDegrees M 1 i - t))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) t (kernelVectors M 0) q)

local notation "v" => fiberPoint q y (gemPoint F) hq.point
local notation "π" => RelativeMorphism.ofSimplex₀
  (fiberProj q (gemPoint F) (pathStart _) (pathEnd _)) v y
  (fiberProj_fiberPoint q y (gemPoint F) hq.point)

variable (hv : (pointedSquares (fiberPoint q (gemPoint (fun i => coverDegrees M 0 i - t))
    (gemPoint (fun i => coverDegrees M 1 i - t)) hq.point)).Adem)

local notation "p" => shiftedPullback π t hv hy
local notation "B" => shiftedModule (pointedSquares y) t hy

/-- The comparison identifies the projected free classes with the input module.
The remaining generation test is only on the image of projection. -/
theorem initial_kernel (j : PMap z y) (b : PMap z v)
    (hL : ∀ k, Function.Bijective (L.map k))
    (hj : ReadsPoint z d t j.map (by simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z))
      (BrownGitler.precomp (coverMap M) L))
    (hb : b.map ≫ (π).map = j.map)
    (A : (freeCover M).Hom B) (ha : ReadsPoint y d t (𝟙 _) rfl A)
    (hA : ∀ i : Σ k, (syzygy M 1).grade k, ∀ h : t ≤ i.1,
      pointRep y (q ≫ gemProjection F i) (congrArg ((gemProjection F i).app _) hq.point) =
        A.map i.1 (kernelVectors M 0 i) h) :
    (∀ k a, (p).map k (A.map k a) = 0 ↔ (coverMap M).map k a = 0) ∧
    (∃ S : M.Hom (shiftedModule (pointedSquares v) t hv),
      (∀ k a, S.map k ((coverMap M).map k a) = (p).map k (A.map k a)) ∧
      ∀ k u, (shiftedPullback b t hz hv).map k (S.map k u) = L.map k u) ∧
    ((∀ n, LinearMap.ker (pointPullLinear j n) = LinearMap.ker (pointPullLinear π n)) ↔
      ∀ k u, ∃ a, (p).map k (A.map k a) = (p).map k u) := by
  let r := shiftedPullback b t hz hv
  have hj' : j.map.app _ z = y := by
    simpa using j.map_eq_of_mem z (Subcomplex.mem_ofSimplex_obj z)
  have he := evaluation_restriction z d t hz hy j.map hj' A
    (BrownGitler.precomp (coverMap M) L) ha hj
  have hr (k a) : r.map k ((p).map k (A.map k a)) = L.map k ((coverMap M).map k a) := by
    rw [show r = shiftedPullback b t hz hv from rfl, strict_restriction π b j hb t hy hv hz]
    exact he k a
  have hk (k a) : (p).map k (A.map k ((kerIn (coverMap M)).map k a)) = 0 := by
    funext h
    rw [shiftedPullback_apply]
    let i : Σ k, (syzygy M 1).grade k := ⟨k, a⟩
    change pointPullLinear π (k - t) (A.map i.1 (kernelVectors M 0 i) h) = 0
    rw [← hA i h]
    exact fiber_coordinate_zero q y (gemPoint F) hq.point (gemProjection F i) rfl
  obtain ⟨hc, hs⟩ := augmentation_descent A p r L (fun k => (hL k).1) hr hk
  refine ⟨hc, hs, ?_⟩
  have hcomp : (b.comp π (by simp) : PMap z y) = j := RelativeMorphism.ext hb
  have hu := kernel_unshift π b t hy hv hz
  rw [hcomp] at hu
  exact hu.trans (augmentation_image A p r L hL hr hc)

end HigherToposTheory.WielandTower
