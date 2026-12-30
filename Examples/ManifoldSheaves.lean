module

import HigherToposTheory.Chapter7.CoveringDimensionEuclidean
import HigherToposTheory.Chapter7.ManifoldSheaves
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Sheaves on manifolds

1. The points of the plane with a rational coordinate form a subspace of covering dimension at most
   `2`. It is neither closed nor locally compact.
2. The two-dimensional sphere is a compact manifold. It has covering dimension at most `2`, and its
   ∞-topos of sheaves is hypercomplete.
3. The closed half space of dimension `n` is a manifold with boundary, and its ∞-topos of sheaves
   has enough points.
4. The line with two origins is not Hausdorff, but every point has an open neighbourhood
   homeomorphic to the real line. So its ∞-topos of sheaves is locally of homotopy dimension at
   most `1`. This does not follow from the theorem for paracompact Hausdorff spaces.
-/

open HigherToposTheory SSet Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace HigherToposTheory.Examples.ManifoldSheaves

/-- The points of the plane with a rational coordinate. -/
def rationalLines : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∃ i, ¬ Irrational (x i)}

/-- A subspace of the plane which is not locally compact. -/
example : HasCoveringDimLE rationalLines 2 := by
  have h : IsEmbedding (Subtype.val : rationalLines → _) := .subtypeVal
  simpa using hasCoveringDimLE_of_isEmbedding h

/-- The two-dimensional sphere. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- The covering dimension of the two-dimensional sphere, and sheaves on this sphere. -/
example : HasCoveringDimLE S2 2 ∧
    hypercompletion (sheavesOfSpace (ULift.{1} S2) spaces.{0} : SSet.{1}) = ⊤ :=
  ⟨by simpa using hasCoveringDimLE_of_modelWithCorners S2 (𝓡 2),
    hypercompletion_sheavesOfSpace_eq_top_of_modelWithCorners S2 (𝓡 2)⟩

/-- Sheaves on a closed half space. -/
example (n : ℕ) [NeZero n] :
    HasEnoughPoints (sheavesOfSpace (ULift.{1} (EuclideanHalfSpace n)) spaces.{0} : SSet.{1}) :=
  hasEnoughPoints_sheavesOfSpace_of_modelWithCorners _ (𝓡∂ n)

/-! ### The line with two origins -/

/-- Two points of `ℝ × Bool` are identified if they are equal or have the same nonzero first
component. -/
def setoid : Setoid (ℝ × Bool) where
  r p q := p.1 = q.1 ∧ (p.1 = 0 → p.2 = q.2)
  iseqv :=
    { refl _ := ⟨rfl, fun _ ↦ rfl⟩
      symm h := ⟨h.1.symm, fun h₀ ↦ (h.2 (h.1.trans h₀)).symm⟩
      trans h h' := ⟨h.1.trans h'.1, fun h₀ ↦ (h.2 h₀).trans (h'.2 (h.1.symm.trans h₀))⟩ }

/-- The line with two origins. -/
abbrev Line : Type := Quotient setoid

/-- The projection of the line with two origins to the real line. -/
def proj : Line → ℝ := Quotient.lift Prod.fst fun _ _ h ↦ h.1

theorem continuous_proj : Continuous proj := continuous_fst.quotient_lift _

/-- The two embeddings of the real line. -/
def incl (b : Bool) (x : ℝ) : Line := Quotient.mk setoid (x, b)

theorem continuous_incl (b : Bool) : Continuous (incl b) :=
  continuous_quotient_mk'.comp (by fun_prop)

theorem incl_eq {x : ℝ} (hx : x ≠ 0) (b c : Bool) : incl b x = incl c x :=
  Quotient.sound ⟨rfl, fun h ↦ (hx h).elim⟩

theorem isOpen_range_incl (b : Bool) : IsOpen (Set.range (incl b)) := by
  have h : Quotient.mk setoid ⁻¹' Set.range (incl b) = {p | p.2 = b} ∪ {p | p.1 ≠ 0} := by
    ext ⟨x, c⟩
    refine ⟨fun ⟨y, hy⟩ ↦ ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := Quotient.exact hy
      by_cases hx : x = 0
      · exact Or.inl (h₂ (h₁.trans hx)).symm
      · exact Or.inr hx
    · rintro (rfl | hx)
      · exact ⟨x, rfl⟩
      · exact ⟨x, incl_eq hx b c⟩
  exact isQuotientMap_quotient_mk'.isOpen_preimage.1 (h ▸
    ((isOpen_discrete {b}).preimage continuous_snd).union
      (isOpen_compl_singleton.preimage continuous_fst))

/-- The line with two origins is not Hausdorff: its two origins are limits of the same nets. -/
theorem not_t2Space_line : ¬ T2Space Line := fun _ ↦ by
  have h (b : Bool) : Tendsto (incl false) (𝓝[≠] 0) (𝓝 (incl b 0)) :=
    (((continuous_incl b).tendsto 0).mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun x hx ↦ incl_eq hx b false)
  have h₀ := Quotient.exact (tendsto_nhds_unique (h false) (h true))
  exact Bool.false_ne_true (h₀.2 rfl)

/-- Sheaves on the line with two origins. -/
example : IsLocallyOfHomotopyDimensionLE.{0} (sheavesOfSpace (ULift.{1} Line) spaces.{0}) (1 : ℕ) ∧
    HasEnoughPoints (sheavesOfSpace (ULift.{1} Line) spaces.{0} : SSet.{1}) := by
  have h := isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_forall_isEmbedding (E := ℝ)
    (M := Line) fun x ↦ by
      obtain ⟨⟨y, b⟩, rfl⟩ := Quotient.exists_rep x
      -- The image of `incl b` is homeomorphic to `ℝ` by the projection.
      let e : (⟨_, isOpen_range_incl b⟩ : Opens Line) ≃ₜ ℝ :=
        { toFun x := proj x
          invFun y := ⟨incl b y, y, rfl⟩
          left_inv := by rintro ⟨_, y, rfl⟩; rfl
          right_inv _ := rfl
          continuous_toFun := continuous_proj.comp continuous_subtype_val
          continuous_invFun := (continuous_incl b).subtype_mk _ }
      exact ⟨_, e, ⟨y, rfl⟩, e.isEmbedding⟩
  rw [Module.finrank_self] at h
  exact ⟨h, h.hasEnoughPoints_sheavesOfSpace⟩

end HigherToposTheory.Examples.ManifoldSheaves
