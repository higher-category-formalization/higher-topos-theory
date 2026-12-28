module

public import HigherToposTheory.Chapter7.WielandJointCoordinates
public import HigherToposTheory.Chapter7.WielandKernelStep
public import HigherToposTheory.Chapter7.WielandFiberKernel
import HigherToposTheory.Chapter7.WielandJointCylinder
import HigherToposTheory.Chapter7.WielandComparisonHomotopy

/-!
# Propagating the comparison kernel to the next fiber

For HTT Warning 7.2.2.31, suppose the current stage is generated in pointed
cohomology by the joint map to the previous stage and the attaching space.
On the next fiber the attaching coordinate can be contracted. Consequently
the entire image from the current stage comes from the preceding one, so the
previous comparison kernel equality implies the next.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

variable {X V Y Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y)

local notation "w" => fiberPoint f v y hf
local notation "q" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) w v (fiberProj_fiberPoint f v y hf)

/-- After restriction to the new fiber, evaluate a joint class with its second
coordinate fixed at the pointed vertex. This includes classes in degree zero. -/
theorem joint_restriction (n : ℕ) (a : PointH (X := X ⊗ Y) (⟨x, y⟩ : (X ⊗ Y) _⦋0⦌) n) :
    pointPullLinear q n (pointPullLinear (Y := X ⊗ Y) (jointMap π f hf) n a) =
      pointPullLinear q n (pointPullLinear π n (pointPullLinear (Y := X ⊗ Y) (jointZero x y) n a)) := by
  have hnull : RelCylinder (.ofSimplex w) ((q).map ≫ f) (SSet.const y) := by
    obtain ⟨H, h₀, h₁, ha⟩ :=
      (rel_iff_exists_fiberLift f v y hf (q).map w (fiberProj_fiberPoint f v y hf)).mpr
        ⟨𝟙 _, by simp, by simp⟩
    refine ⟨H, h₀, h₁, ?_⟩
    change _ = _ ≫ _ ≫ fiberProj f y (pathStart Y) (pathEnd Y) ≫ f
    rw [ha, Subcomplex.ofSimplex_ι, comp_const, ← Category.assoc (SSet.const w) _ f,
      const_comp, fiberProj_fiberPoint, const_comp, hf]
  have he := pointPullLinear_of_rel ((q).comp (jointMap π f hf) (by simp only [comp_const]))
    (((q).comp π (by simp only [comp_const]) : PMap w x).comp (jointZero x y) (by simp only [comp_const])) (by
      rw [comp_jointMap_map, comp_jointZero_map]
      exact joint_cylinder _ _ _ hnull) n
  rw [pointPullLinear_comp (jointMap π f hf) q,
    pointPullLinear_comp (jointZero x y) ((q).comp π (by simp only [comp_const]) : PMap w x),
    pointPullLinear_comp π q] at he
  exact DFunLike.congr_fun he a

/-- Under joint generation, the kernel condition for the comparison to the
previous stage propagates along any pointed lift into the new fiber. -/
theorem joint_kernel_step (j : PMap z w)
    (hprev : ∀ n, LinearMap.ker
      (pointPullLinear ((j.comp q (by simp) : PMap z v).comp π (by simp)) n) =
        LinearMap.ker (pointPullLinear π n))
    (hgen : ∀ n, Function.Surjective (pointPullLinear (Y := X ⊗ Y) (jointMap π f hf) n)) :
    ∀ n, LinearMap.ker (pointPullLinear (j.comp q (by simp)) n) =
      LinearMap.ker (pointPullLinear q n) := by
  apply kernel_step π q j hprev
  intro n a
  obtain ⟨b, rfl⟩ := hgen n a
  exact ⟨_, joint_restriction π f hf n b⟩

end HigherToposTheory.WielandTower
