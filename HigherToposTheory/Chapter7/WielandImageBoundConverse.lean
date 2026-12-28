module

public import HigherToposTheory.Chapter7.WielandRestrictedSpanRestriction
import all HigherToposTheory.Chapter7.WielandRestrictedSpanImage

/-!
# Recognizing the restricted span

For HTT Warning 7.2.2.31, agreement with a base pullback on the next fiber
already gives a sum of two generators of the restricted span.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.ImageBound

open RestrictedSpan

variable {X V Y : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {y : Y _⦋0⦌}
    (π : PMap v x) (f : V ⟶ Y) (hf : f.app _ v = y)

local notation "w" => fiberPoint f v y hf
local notation "q" => RelativeMorphism.ofSimplex₀
  (fiberProj f y (pathStart Y) (pathEnd Y)) w v (fiberProj_fiberPoint f v y hf)

/-- A base pullback factors through the joint map, and the difference is killed on the fiber. -/
theorem span_of_fromBase (n : ℕ) (a : PointH v n) (h : FromBase π q n a) :
    Span π f hf n a := by
  obtain ⟨b, hb⟩ := h
  let p : PMap (X := X ⊗ Y) ⟨x, y⟩ x := RelativeMorphism.ofSimplex₀ (fst X Y) _ _ rfl
  have hp : (jointMap π f hf).comp p (by simp) = π :=
    RelativeMorphism.ext (lift_fst π.map f)
  have hbase : Span π f hf n (pointPullLinear π n b) := by
    have he := pointPullLinear_comp p (jointMap π f hf) n
    rw [hp] at he
    rw [he]
    exact Span.joint (pointPullLinear p n b)
  have hk : Span π f hf n (a - pointPullLinear π n b) :=
    Span.killed (by rw [map_sub, hb, sub_self])
  simpa only [sub_add_cancel] using hk.add hbase

/-- Membership in the restricted span is detected by restriction to the next fiber. -/
theorem span_iff (n : ℕ) (a : PointH v n) : Span π f hf n a ↔ FromBase π q n a :=
  ⟨Span.fromBase, span_of_fromBase π f hf n a⟩

end HigherToposTheory.WielandTower.ImageBound
