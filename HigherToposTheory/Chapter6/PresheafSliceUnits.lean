module

public import HigherToposTheory.Chapter6.PresheafSphereTests
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.SpacesSliceMappingReflection
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# Relative truncation units under presheaf evaluation

HTT 6.5.3.10, printed p. 679. As in the proof of Proposition 5.5.6.28, left
exactness puts the evaluation of each truncated test object in the correct
subcategory. Use the *same* edge to a final object before and after evaluation:
the condition on the target slice is independent of the chosen unit witness.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u

namespace HigherToposTheory.presheaves

open SpacesSliceMapping

noncomputable section

variable {C : SSet.{u}} (b : (presheaves C) _⦋0⦌)

local notation "z" => (SSet.const b : Δ[0] ⟶ presheaves C)
local notation "D" => simplicialOvercategory z

/-- Finite limits in the original point slice, in its own universe. -/
theorem finiteLimits_slice : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite →
    ∀ p : K ⟶ D, ∃ c, IsInfinityLimit p c := by
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun i ↦ by infer_instance
  obtain ⟨q, hq, hl⟩ := exists_limitDiagram_slice b p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  exact hl

/-- Evaluation preserves finite limits even after passing to the actual slice. -/
theorem isLeftExact_pointSliceMap_evaluation (x : C _⦋0⦌) :
    IsLeftExact (pointSliceMap (evaluation x) b) := by
  let := quasicategory_simplicialOvercategory z
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams
    ((admitsFiniteColimits_op_iff_exists_isInfinityLimit).2
      (fun _ hK ↦ finiteLimits_slice b hK)) _).2
  intro K hK q hq
  let : FunctorToTypes.Small.{u} K := fun i ↦ by infer_instance
  exact (isLimitDiagram_slice_iff b q).1 hq x

/-- In particular both final vertices and relative 0-types are preserved. -/
theorem isTruncatedObject_pointSliceMap_evaluation (x : C _⦋0⦌) {k : ℤ}
    {t : D _⦋0⦌} (ht : IsTruncatedObject k t) :
    IsTruncatedObject k ((pointSliceMap (evaluation x) b).app (op ⦋0⦌) t) := by
  let := quasicategory_simplicialOvercategory z
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  exact (isLeftExact_pointSliceMap_evaluation b x).isTruncatedObject_map
    (finiteLimits_slice b) k ht

variable {b} {a : (presheaves C) _⦋0⦌} (f : Edge a b)

/-- Fix a single candidate localization unit, with target the identity over `b`. -/
theorem exists_relativeUnitEdge :
    ∃ t : D _⦋0⦌, IsTruncatedObject (-2) t ∧ Nonempty (Edge (overcategoryVertex f) t) := by
  let := quasicategory_simplicialOvercategory z
  have ht : IsTruncatedObject (-2) (overcategoryVertex (Edge.id b)) := by
    rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      isTruncatedMorphism_neg_two_iff_isIso, HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨t⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (HomotopyCategory.mk
    (overcategoryVertex f)))
  exact ⟨_, ht, ⟨e⟩⟩

/-- Identify the component test with localization of the image of the fixed edge.
This does not assert that a left exact functor preserves localization units. -/
theorem hasFinalRelativeTruncation_evaluation_iff (x : C _⦋0⦌) (k : ℤ)
    {t : D _⦋0⦌} (ht : IsTruncatedObject (-2) t) (e : Edge (overcategoryVertex f) t) :
    HasFinalRelativeTruncation k (f.map (evaluation x)) ↔
    IsLocalizationMorphism (truncatedObjectProperty k _)
      (SSet.yonedaEquiv.symm (e.map (pointSliceMap (evaluation x) b)).edge) := by
  let := quasicategory_simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  have ht' := isTruncatedObject_pointSliceMap_evaluation b x ht
  unfold HasFinalRelativeTruncation
  rw [← pointSliceMap_overcategoryVertex]
  refine ⟨?_, fun h ↦ ⟨_, ht', _, h⟩⟩
  rintro ⟨y, hy, u, hu⟩
  exact isTruncationUnit_of_sourceIso_of_final k u _ (Iso.refl _) hy ht' hu

end

end HigherToposTheory.presheaves
