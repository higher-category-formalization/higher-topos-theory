module

import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.InverseImageSheaves
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Fiber products of a point of the real line with the closed point `0`

Let `U = ℝ ∖ {0}`, so that `Shv(ℝ)/U` is the closed subtopos `Shv({0})` of `Shv(ℝ)`. A point `t` of
the line gives a geometric morphism `t_* : Shv(pt) ⟶ Shv(ℝ)`. HTT Proposition 7.3.2.12 gives its
fiber product with `Shv(ℝ)/U` in the ∞-category `RTop`. It is equivalent to the ∞-category of
sheaves on the fiber product of `{t}` and `{0}` over the line.

1. If `t = 0`, the projection from the fiber product to `Shv(pt)` is an isomorphism.
2. If `t ≠ 0`, it is not, and the fiber product is the ∞-topos of sheaves on the empty space.
-/

open CategoryTheory HigherToposTheory MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedSubtoposFiberProduct HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

namespace ClosedSubtoposFiberProductExamples

noncomputable section

/-- The real line. -/
abbrev Line : Type 1 := ULift.{1} ℝ

/-- The space with one point. -/
abbrev Pt : Type 1 := PUnit.{2}

instance : Small.{0} Line := inferInstance

/-- `Shv(ℝ)`. -/
abbrev T : SSet.{1} := (sheavesOfSpace Line spaces.{0} : SSet.{1})

/-- `Shv(pt)`. -/
abbrev P : SSet.{1} := (sheavesOfSpace Pt spaces.{0} : SSet.{1})

instance : T.Quasicategory := (isInfinityTopos_sheavesOfSpace Line).quasicategory
instance : P.Quasicategory := (isInfinityTopos_sheavesOfSpace Pt).quasicategory

/-- The complement of `0`. -/
def U : Opens Line := ⟨{x | x.down ≠ 0}, isOpen_ne.preimage continuous_uliftDown⟩

/-- The point `t` of the line. -/
def point (t : ℝ) : C(Pt, Line) := ⟨fun _ ↦ ⟨t⟩, continuous_const⟩

/-- The geometric morphism `t_* : Shv(pt) ⟶ Shv(ℝ)`. -/
def pointMorphism (t : ℝ) : GeometricMorphism.{0, 1} P T where
  sourceTopos := isInfinityTopos_sheavesOfSpace Pt
  targetTopos := isInfinityTopos_sheavesOfSpace Line
  pushforward := sheafDirectImage (point t) spaces.{0}
  inverseImage := sheafPullback (point t)
  adjunction := sheafPullback_isLeftAdjoint (point t)
  leftExact := isLeftExact_sheafPullback (point t)

/-- The class of the subterminal sheaf of `U`. -/
def subterminalU : SubterminalClass T :=
  subterminalClassMk ⟨openSubterminal U, isTruncatedObject_openSubterminal U⟩

/-- The object `t^* s_U` of `Shv(pt)`. -/
abbrev V (t : ℝ) : P _⦋0⦌ := (sheafPullback (point t)).app (op ⦋0⦌) (openSubterminal U)

theorem comap_point_eq_bot_iff (t : ℝ) : U.comap (point t) = ⊥ ↔ t = 0 := by
  rw [← not_iff_not, ← Ne, Opens.ne_bot_iff_nonempty]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨PUnit.unit, h⟩⟩

/-- The closed subtopos of `Shv(pt)` is everything if and only if `t = 0`. -/
theorem closedSubtopos_eq_top_iff (t : ℝ) : closedSubtopos P (V t) = ⊤ ↔ t = 0 := by
  have h := range_le_closedSubtopos_iff_comp (φ := 𝟙 P) (isInfinityTopos_sheavesOfSpace Pt)
    ⟨_, (identityGeometricMorphism (isInfinityTopos_sheavesOfSpace Pt)).adjunction,
      (identityGeometricMorphism (isInfinityTopos_sheavesOfSpace Pt)).leftExact⟩
    (sheafPullback_isLeftAdjoint (point t)) (openSubterminal U)
  rw [Category.id_comp, range_sheafDirectImage_le_closedSubtopos_iff, comap_point_eq_bot_iff] at h
  rw [← h, ← top_le_iff]
  have : Subcomplex.range (𝟙 P) = ⊤ := Subfunctor.range_id _
  rw [this]

/-- The fiber product of `t_* : Shv(pt) ⟶ Shv(ℝ)` and `Shv(ℝ)/U ⟶ Shv(ℝ)` in `RTop`: there is a
pullback square whose left side is an isomorphism if and only if `t = 0`. -/
theorem exists_fiberProduct (t : ℝ) :
    ∃ (W : SSet.{1}) (i : GeometricMorphism.{0, 1} W P)
      (j : GeometricMorphism.{0, 1} (closedSubtopos T (openSubterminal U) : SSet.{1}) T)
      (σ : (Δ[1] : SSet.{2}) ⊗ Δ[1] ⟶ rTop.{0}), IsPullbackSquare σ ∧
        squareBottomEdge σ = geometricMorphismEdge (pointMorphism t) ∧
        squareLeftEdge σ = geometricMorphismEdge i ∧ squareRightEdge σ = geometricMorphismEdge j ∧
        j.pushforward = (closedSubtopos T (openSubterminal U)).ι ∧
        (∃ e : (sheavesOfSpace ↥(U.comap (point t) : Set Pt)ᶜ spaces.{0} : SSet.{1}) ⟶ W,
          categoricalEquivalences e) ∧
        (IsIso i.pushforward ↔ t = 0) := by
  obtain ⟨i, j, -, σ, hi, hj, -, -, hBot, hLeft, hRight, -, hσ⟩ :=
    exists_isPullbackSquare_closedSubtopos (pointMorphism t) subterminalU
  refine ⟨_, i, j, σ, hσ, hBot, hLeft, hRight, hj,
    (exists_sheaves_equivalence_closedSubtopos_sheafPullback (point t) U).imp fun _ h ↦ h.1, ?_⟩
  rw [hi, ← closedSubtopos_eq_top_iff]
  change IsIso (closedSubtopos P (V t)).ι ↔ _
  constructor
  · intro h
    rw [← Subfunctor.range_ι (closedSubtopos P (V t))]
    exact Subfunctor.range_eq_top _
  · intro h
    rw [h]
    infer_instance

/-- For `t ≠ 0` the fiber product is the ∞-topos of sheaves on the empty space. -/
example {t : ℝ} (ht : t ≠ 0) : IsEmpty ↥(U.comap (point t) : Set Pt)ᶜ :=
  ⟨fun x ↦ x.2 ht⟩

end

end ClosedSubtoposFiberProductExamples
