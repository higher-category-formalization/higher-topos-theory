module

public import HigherToposTheory.Chapter1.EuclideanSpherePower
public import HigherToposTheory.Chapter1.SphereExtendsToBall
import all HigherToposTheory.Chapter1.EuclideanSpherePower
import all HigherToposTheory.Chapter1.WeakHomotopySphere
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Trivial sphere classes and extension over a ball

A homotopy of cube representatives relative to the boundary descends to a free
nullhomotopy of the sphere map, which extends over the ball. Conversely, when an
extension is given, sliding every point of the ball along a straight segment to
the chosen basepoint contracts the cube representative while fixing its boundary.
-/

public section

open Metric
open scoped Topology unitInterval

namespace HigherToposTheory.SpherePower

noncomputable section

private abbrev Ball (n : ℕ) := closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

private def contractBall {n : ℕ} (b : Ball n) : C(I × Ball n, Ball n) where
  toFun p := ⟨AffineMap.lineMap p.2.val b.val p.1.val,
    (convex_closedBall _ _).lineMap_mem p.2.property b.property p.1.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop

private theorem contractBall_zero {n : ℕ} (a b : Ball n) : contractBall b (0, a) = a :=
  Subtype.ext (AffineMap.lineMap_apply_zero _ _)

private theorem contractBall_one {n : ℕ} (a b : Ball n) : contractBall b (1, a) = b :=
  Subtype.ext (AffineMap.lineMap_apply_one _ _)

private theorem contractBall_base {n : ℕ} (b : Ball n) (s : I) : contractBall b (s, b) = b := by
  apply Subtype.ext
  exact AffineMap.lineMap_same_apply _ _

/-- The class of a based Euclidean sphere map is trivial precisely when that same
map extends to the closed unit ball. The extension agrees on the entire boundary. -/
theorem classAt_eq_one_iff_extends {n : ℕ} (o : EuclideanSphere (n + 1)) {X : Type*} [TopologicalSpace X]
    {x : X} (f : C(EuclideanSphere (n + 1), X)) (hf : f o = x) :
    classAt o f hf = 1 ↔
      ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin ((n + 1) + 1))) 1, X),
        g.comp (SphereExtendsToBall.sphereInclusion (n + 1)) = f := by
  constructor
  · intro h
    rw [HomotopyGroup.one_def] at h
    apply (SphereExtendsToBall.homotopic_const_iff_exists_extension _ _).mp
    refine ⟨x, HigherToposTheory.homotopic_of_sphereCube o _ _ ?_⟩
    exact Quotient.exact h
  · rintro ⟨g, rfl⟩
    rw [HomotopyGroup.one_def]
    apply Quotient.sound
    let i := SphereExtendsToBall.sphereInclusion (n + 1)
    let b := i o
    let c := i.comp (HigherToposTheory.sphereCube o)
    change (g.comp c).HomotopicRel (ContinuousMap.const _ x) (Cube.boundary _)
    refine ⟨{ toFun := fun p ↦ g (contractBall b (p.1, c p.2))
              continuous_toFun := by fun_prop
              map_zero_left := fun t ↦ congrArg g (contractBall_zero (c t) b)
              map_one_left := fun t ↦ (congrArg g (contractBall_one (c t) b)).trans hf
              prop' := ?_ }⟩
    intro s t ht
    change g (contractBall b (s, c t)) = g (c t)
    have h : c t = b := congrArg i (HigherToposTheory.sphereCube_boundary o ht)
    rw [h, contractBall_base]

end
end HigherToposTheory.SpherePower
