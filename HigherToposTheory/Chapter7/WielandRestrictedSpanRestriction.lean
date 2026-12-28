module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanCup
public import HigherToposTheory.Chapter7.WielandRestrictedSpanSpan
public import HigherToposTheory.Chapter7.WielandJointGeneration
import all HigherToposTheory.Chapter7.WielandRestrictedSpanImage

/-!
# Restricting generated classes to the next fiber

For HTT Warning 7.2.2.31, joint pullbacks agree with base pullbacks on
the next fiber. Classes killed by restriction agree there with zero.
Both kinds of generators thus satisfy the hypothesis of `kernel_step`,
and this agreement persists under sums, squares and cup products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.RestrictedSpan

variable {X V Y Z : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌}
    (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y)

local notation "w" => fiberPoint f v y hf
local notation "q" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) w v (fiberProj_fiberPoint f v y hf)

variable {π f hf} in
/-- Every class in the span restricts to a class from the preceding stage. -/
theorem Span.fromBase {n : ℕ} {a : PointH v n} (h : Span π f hf n a) : FromBase π q n a := by
  induction h with
  | joint b => exact ⟨_, joint_restriction π f hf _ b⟩
  | killed ha => exact ⟨0, by rw [ha, map_zero, map_zero]⟩
  | add _ _ ha hb => exact ha.add hb
  | square i _ ha => exact ha.square i
  | cup _ _ _ _ hc _ _ ha hb => exact ha.cup hb hc

/-- Generation modulo the restriction kernel suffices to propagate the
comparison kernel equality to the next fiber. -/
theorem span_kernel_step (j : PMap z w)
    (hprev : ∀ n, LinearMap.ker
      (pointPullLinear ((j.comp q (by simp) : PMap z v).comp π (by simp)) n) =
        LinearMap.ker (pointPullLinear π n))
    (hgen : ∀ n a, Span π f hf n a) :
    ∀ n, LinearMap.ker (pointPullLinear (j.comp q (by simp)) n) =
      LinearMap.ker (pointPullLinear q n) :=
  kernel_step π q j hprev fun n a => (hgen n a).fromBase

end HigherToposTheory.WielandTower.RestrictedSpan
