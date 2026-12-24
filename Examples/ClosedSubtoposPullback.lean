module

import HigherToposTheory.Chapter7.ClosedSubtoposPullback
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.InverseImageSheaves
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The closed subtopos of the real line at the complement of `0`, pulled back to two points

Let `p` be the map from the discrete space `{false, true}` to the real line with `p false = 0` and
`p true = 1`, and let `U = ℝ ∖ {0}`. Then `p⁻¹(U) = {true}`, and for the geometric morphism
`p_* : Shv({false, true}) ⟶ Shv(ℝ)` the closed subtopos at `p^* s_U` in HTT Proposition 7.3.2.12 is
the closed subtopos at `{true}`, which is equivalent to `Shv({false})`.

1. It is a proper subcategory of `Shv({false, true})`.
2. The geometric morphism given by the point `false` factors through it, and the one given by the
   point `true` does not.
3. The same holds for their composites with `p_*` and the closed subtopos `Shv(ℝ)/U`, that is, for
   the points `0` and `1` of the line, in accordance with the proposition.
4. In the pullback square of the ∞-categories of geometric morphisms out of `Shv(pt)`, the vertical
   maps are not isomorphisms.
-/

open CategoryTheory HigherToposTheory Opposite SSet TopologicalSpace
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedSubtoposLocalization
open scoped Simplicial

namespace ClosedSubtoposPullbackExamples

noncomputable section

/-- The discrete space with two points. -/
abbrev Two : Type 1 := ULift.{1} Bool

/-- The real line. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The space with one point. -/
abbrev Pt : Type 1 := PUnit.{2}

instance : Small.{0} Two := inferInstance
instance : Small.{0} Line := inferInstance

/-- The map with the values `0` and `1`. -/
def p : C(Two, Line) := ⟨fun b ↦ ⟨if b.down then 1 else 0⟩, continuous_of_discreteTopology⟩

/-- The complement of `0`. -/
def U : Opens Line := ⟨{x | x.down ≠ 0}, isOpen_ne.preimage continuous_uliftDown⟩

/-- The points `false` and `true`. -/
def point (b : Bool) : C(Pt, Two) := ⟨fun _ ↦ ⟨b⟩, continuous_const⟩

theorem mem_comap_iff (b : Two) : b ∈ U.comap p ↔ b.down = true := by
  change (if b.down then (1 : ℝ) else 0) ≠ 0 ↔ _
  cases b.down <;> simp

theorem comap_point_eq_bot_iff (b : Bool) : (U.comap p).comap (point b) = ⊥ ↔ b = false := by
  rw [← not_iff_not, ← Ne, Opens.ne_bot_iff_nonempty, Bool.not_eq_false]
  exact ⟨fun ⟨_, h⟩ ↦ (mem_comap_iff _).1 h, fun h ↦ ⟨PUnit.unit, (mem_comap_iff _).2 h⟩⟩

/-- `Shv({false, true})`. -/
abbrev S : SSet.{1} := (sheavesOfSpace Two spaces.{0} : SSet.{1})

/-- `Shv(ℝ)`. -/
abbrev T : SSet.{1} := (sheavesOfSpace Line spaces.{0} : SSet.{1})

/-- The object `p^* s_U` of `Shv({false, true})`. -/
abbrev V : S _⦋0⦌ := (sheafPullback p).app (op ⦋0⦌) (openSubterminal U)

instance : S.Quasicategory := (isInfinityTopos_sheavesOfSpace Two).quasicategory
instance : T.Quasicategory := (isInfinityTopos_sheavesOfSpace Line).quasicategory

theorem isGeometricMorphism_direct {A B : Type 1} [TopologicalSpace A] [TopologicalSpace B]
    [Small.{0} A] [Small.{0} B] (q : C(A, B)) :
    IsGeometricMorphism (sheafDirectImage q spaces.{0}) :=
  ⟨sheafPullback q, sheafPullback_isLeftAdjoint q, isLeftExact_sheafPullback q⟩

/-! ### The points of `{false, true}` -/

/-- The point `b` of the two-point space factors through the closed subtopos at `p^* s_U` if and
only if `b = false`. -/
theorem range_point_le_iff (b : Bool) :
    Subcomplex.range (sheafDirectImage (point b) spaces.{0}) ≤ closedSubtopos S V ↔ b = false := by
  rw [closedSubtopos_sheafPullback_openSubterminal, range_sheafDirectImage_le_closedSubtopos_iff,
    comap_point_eq_bot_iff]

/-- The closed subtopos is not all of `Shv({false, true})`. -/
example : closedSubtopos S V ≠ ⊤ := fun h ↦
  Bool.false_ne_true ((range_point_le_iff true).1 (h ▸ le_top)).symm

/-- It is equivalent to the sheaves on the closed subspace `{false}`. -/
example : ∃ e : (sheavesOfSpace ↥(U.comap p : Set Two)ᶜ spaces.{0} : SSet.{1}) ⟶
    (closedSubtopos S V : SSet.{1}), categoricalEquivalences e :=
  (exists_sheaves_equivalence_closedSubtopos_sheafPullback p U).imp fun _ h ↦ h.1

/-! ### The points of the line -/

/-- The point `p b` of the line factors through `Shv(ℝ)/U` if and only if `b = false`. Here this is
computed from the open subset `U` of the line. -/
theorem range_point_line_le_iff (b : Bool) :
    Subcomplex.range (sheafDirectImage (p.comp (point b)) spaces.{0}) ≤
      closedSubtopos T (openSubterminal U) ↔ b = false := by
  rw [range_sheafDirectImage_le_closedSubtopos_iff]
  exact comap_point_eq_bot_iff b

/-- HTT Proposition 7.3.2.12 gives the same condition: the point `b` factors through the closed
subtopos at `p^* s_U` if and only if its image `p b` factors through `Shv(ℝ)/U`. -/
example (b : Bool) : Subcomplex.range (sheafDirectImage (point b) spaces.{0} ≫
    sheafDirectImage p spaces.{0}) ≤ closedSubtopos T (openSubterminal U) ↔ b = false :=
  (range_le_closedSubtopos_iff_comp (isInfinityTopos_sheavesOfSpace Pt)
    (isGeometricMorphism_direct (point b)) (sheafPullback_isLeftAdjoint p) _).symm.trans
      (range_point_le_iff b)

/-- The restriction of `p_*` to the closed subtopoi. -/
abbrev r : (closedSubtopos S V : SSet.{1}) ⟶ (closedSubtopos T (openSubterminal U) : SSet.{1}) :=
  closedSubtoposDirectImage (sheafPullback_isLeftAdjoint p) (openSubterminal U)

/-- The restriction of `p_*` is a geometric morphism, and the square is left adjointable. -/
example : IsGeometricMorphism r ∧ IsLeftAdjointableSquare (strictSquareIso
    (closedSubtoposDirectImage_ι (sheafPullback_isLeftAdjoint p) (openSubterminal U))) :=
  ⟨isGeometricMorphism_closedSubtoposDirectImage
    (exists_isInfinityLimit_of_isInfinityTopos (isInfinityTopos_sheavesOfSpace Line))
    (sheafPullback_isLeftAdjoint p) (isLeftExact_sheafPullback p) _,
    isLeftAdjointableSquare_closedSubtopos _ (isLeftExact_sheafPullback p) _⟩

/-- In the pullback square for the ∞-topos `Shv(pt)` the lower left corner has a vertex, the point
`true`, which does not lift to the upper left corner. So the vertical maps are not isomorphisms. -/
example : ¬ Function.Surjective ((geometricMorphismsPostcomp
    (sheavesOfSpace Pt spaces.{0} : SSet.{1})
      (isGeometricMorphism_closedSubtopos_ι (isInfinityTopos_sheavesOfSpace Two) V)).app
        (op ⦋0⦌)) := by
  intro h
  obtain ⟨f, hf⟩ := exists_functorOfVertex_eq (isGeometricMorphism_direct (point true))
  obtain ⟨g, rfl⟩ := h f
  rw [functorOfVertex_geometricMorphismsPostcomp] at hf
  refine Bool.false_ne_true ((range_point_le_iff true).1 ?_).symm
  rw [← hf]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

end

end ClosedSubtoposPullbackExamples
