module

import HigherToposTheory.Chapter7.OpenExtensionByZeroUniversal
import HigherToposTheory.Chapter7.OpenExtensionByZeroBoundary
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Connected.PathConnected

/-!
# Witnesses for the ordinary open extension-by-zero coefficient

In the actual module-valued sheaf of locally constant functions with support
in an open `W`, empty support gives zero. Over a nonempty `W`, its unit section
is nonzero when the coefficient ring is nontrivial. If the ambient space is
preconnected and `W` omits a point, every global section vanishes, so the
restriction map cannot lift that unit. The last assertion is verified on the
positive real half-line inside the real line with integral coefficients.

These controls adapt the [verified #3832 handoff](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3832#issuecomment-7980963219)
to the actual Mathlib open-cover sheaf category and its linear restrictions.
-/

open CategoryTheory Opposite TopologicalSpace Set
open HigherToposTheory.OpenExtensionByZero

namespace HigherToposTheory.Examples.OpenExtensionByZero

universe u

variable {X : TopCat.{u}} (R : Type u) [CommRing R]

/-- There are no nonzero local sections supported in the empty open. -/
theorem empty_support_zero (U : Opens X) (s : supported R (⊥ : Opens X) U) : s = 0 := by
  apply Subtype.ext
  funext x
  exact supported_zero_off R s x (by simp)

/-- On a nonempty support open, the actual unit section is nonzero. -/
theorem unit_nonzero [Nontrivial R] (W : Opens X) (x : W) : unitSection R W ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun s : supported R W W ↦ s.val x) h)

/-- A global supported section of a preconnected space vanishes whenever the
support open omits a point. Apply local constancy to the zero fiber in the
actual domain of the section. -/
theorem global_zero [PreconnectedSpace X] (W : Opens X) (y : X) (hy : y ∉ W)
    (s : supported R W (⊤ : Opens X)) : s = 0 := by
  let : PreconnectedSpace (⊤ : Opens X) :=
    Subtype.preconnectedSpace (by simpa only [Opens.coe_top] using
      (isPreconnected_univ : IsPreconnected (univ : Set X)))
  have hloc : IsLocallyConstant (s : (⊤ : Opens X) → R) :=
    (locallyConstantOn_iff R _).mp (supported_locallyConstant R s)
  have hz := (hloc.isClopen_fiber 0).eq_univ
    ⟨⟨y, Opens.mem_top y⟩, supported_zero_off R s ⟨y, Opens.mem_top y⟩ hy⟩
  apply Subtype.ext
  funext x
  exact show x ∈ {x | s.val x = 0} from hz.symm ▸ Set.mem_univ x

/-- The sheaf's literal restriction from the whole space cannot lift the unit
on a proper, nonempty open of a preconnected space. -/
theorem unit_not_global [PreconnectedSpace X] [Nontrivial R] (W : Opens X)
    (x : W) (y : X) (hy : y ∉ W) :
    ¬ ∃ s : (sheaf R W).1.obj (op (⊤ : Opens X)),
      (sheaf R W).1.map (homOfLE (le_top : W ≤ ⊤)).op s = unitSection R W := by
  rintro ⟨s, hs⟩
  change restrict R W (le_top : W ≤ ⊤) s = unitSection R W at hs
  rw [global_zero R W y hy s, map_zero] at hs
  exact unit_nonzero R W x hs.symm

/-- The actual positive half-line in the usual real topology. -/
def positiveRealOpen : Opens (TopCat.of ℝ) := ⟨Set.Ioi 0, isOpen_Ioi⟩

/-- A concrete section-level failure of global extension with integral
coefficients, on the usual connected real line. -/
theorem real_line_unit_not_global :
    ¬ ∃ s : (sheaf ℤ positiveRealOpen).1.obj (op (⊤ : Opens (TopCat.of ℝ))),
      (sheaf ℤ positiveRealOpen).1.map (homOfLE (le_top : positiveRealOpen ≤ ⊤)).op s =
        unitSection ℤ positiveRealOpen := by
  refine unit_not_global ℤ positiveRealOpen ⟨1, ?_⟩ 0 ?_
  · change (0 : ℝ) < 1
    exact zero_lt_one
  · change ¬ (0 : ℝ) < 0
    exact lt_irrefl _

/-- The identity morphism corresponds to the original unit under the actual
universal property, on the nonempty positive half-line. -/
example : openFreeEquiv (sheaf ℤ positiveRealOpen) positiveRealOpen (𝟙 _) =
    unitSection ℤ positiveRealOpen := by
  rw [openFreeEquiv_apply]
  rfl

/-- Reconstructing the unit recovers the original identity morphism. -/
example : reconstruct (sheaf ℤ positiveRealOpen) positiveRealOpen
    (unitSection ℤ positiveRealOpen) = 𝟙 _ := by
  exact (congrArg (reconstruct (sheaf ℤ positiveRealOpen) positiveRealOpen)
    (evaluate_id (R := ℤ) positiveRealOpen).symm).trans (reconstruct_evaluate _ _ (𝟙 _))

/-- Restriction to the closed complement of the two-point puncture is epic as
an actual sheaf morphism, although its map on global sections is not surjective. -/
example : Epi (boundaryRestriction ℤ (puncturedOpen (X := TopCat.of ℝ) 0 1)) ∧
    ¬ Function.Surjective (boundaryRestrictLinear ℤ (puncturedOpen (X := TopCat.of ℝ) 0 1) ⊤) :=
  ⟨boundaryRestriction_epi ℤ (puncturedOpen (X := TopCat.of ℝ) 0 1),
    puncturedBoundary_not_surjective (X := TopCat.of ℝ) ℤ 0 1 (by norm_num)⟩

end HigherToposTheory.Examples.OpenExtensionByZero
