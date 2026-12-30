module

public import HigherToposTheory.Chapter6.SplitTruncationUnits
public import HigherToposTheory.Chapter6.ZeroTypeHomDetection
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SplitTruncationUnits
import all HigherToposTheory.Chapter6.SliceConnectivity
import all HigherToposTheory.Chapter6.SpacesSliceMappingModel

/-!
# Detecting the connectivity of a presheaf map

HTT Lemma 6.5.3.10, printed p. 679. The projected sphere legs admit sections
in the original slice. This reduces detection, for all connectivity indices,
to injectivity on components of maps to relative zero-types. No assertion
about evaluation commuting with truncation units is used as a hypothesis.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)

universe u

namespace HigherToposTheory.presheaves

open SpacesSliceMapping

noncomputable section

variable {C : SSet.{u}} {a b : (presheaves C) _⦋0⦌} (f : Edge a b)

local notation "sl" b => simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
local notation "D" => sl b
local notation "π" => simplicialOvercategoryProjection (SSet.const b : Δ[0] ⟶ presheaves C)
local notation "pre" => eHomWhiskerRight SimplicialGeometricHomotopyCategory

/-- A section in the iterated slice gives a section of the projected edge
in the slice over its target. -/
theorem projected_section {s v : D _⦋0⦌} (ev : Edge s v)
    (h : Nonempty (Edge (overcategoryVertex (Edge.id v)) (overcategoryVertex ev))) :
    Nonempty (Edge (overcategoryVertex (Edge.id ((π).app _ v))) (overcategoryVertex (ev.map π))) := by
  obtain ⟨r⟩ := h
  have hr := r.map (pointSliceMap π v)
  rw [pointSliceMap_overcategoryVertex, pointSliceMap_overcategoryVertex, Edge.map_id] at hr
  exact ⟨hr⟩

/-- Detect a final relative zero-truncation for a split edge, using only
components of maps from the given edge into relative zero-types. -/
theorem hasFinalRelativeTruncation_of_split_of_components
    (r : Edge (overcategoryVertex (Edge.id b)) (overcategoryVertex f))
    (hm : ∀ w : D _⦋0⦌, IsTruncatedObject 0 w →
      ∀ s t : π₀ (rightMappingSpace (overcategoryVertex f) w),
        (∀ x : C _⦋0⦌,
          let m := rightMappingSpaceMap (pointSliceMap (evaluation x) b) (overcategoryVertex f) w
          mapπ₀ m s = mapπ₀ m t) → s = t)
    (h : ∀ x, HasFinalRelativeTruncation 0 (f.map (evaluation x))) :
    HasFinalRelativeTruncation 0 f := by
  let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
  let E (x : C _⦋0⦌) := simplicialOvercategory
    (SSet.const ((evaluation x).app (op ⦋0⦌) b) : Δ[0] ⟶ spaces.{u})
  let : ∀ x, (E x).Quasicategory := fun _ ↦ quasicategory_simplicialOvercategory _
  have ht : IsTruncatedObject (-2) (overcategoryVertex (Edge.id b)) := by
    rw [← isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      isTruncatedMorphism_neg_two_iff_isIso, HomotopyCategory.homMk_id]
    infer_instance
  obtain ⟨t⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1 ht).isTerminal_homotopyCategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom (t.from (HomotopyCategory.mk
    (overcategoryVertex f)))
  refine ⟨_, ht, e, (isLocalizationMorphism_iff_isIso_precompose_edge _ e).2
    ⟨ht.mono (by decide : (-2 : ℤ) ≤ 0), fun w hw ↦ ?_⟩⟩
  change IsTruncatedObject 0 w at hw
  change IsIso (pre (eEdge e) (eVertex D w))
  refine ⟨pre (eEdge r) (eVertex D w), split_precompose ht e r w, ?_⟩
  apply homotopyHomMap_jointly_monic_of_components (E := E)
    (fun x ↦ pointSliceMap (evaluation x) b) _ _ hw (hm w hw)
  intro x
  exact relativeUnit_inverse_evaluation f x (h x) ht e r hw

/-- The remaining component comparison only concerns the slice over the
**source** of the edge. The same hypothesis works for every index. -/
theorem isNConnective_of_evaluation_of_components
    (hm : ∀ v w : (sl a) _⦋0⦌, IsTruncatedObject 0 w →
      ∀ s t : π₀ (rightMappingSpace v w),
        (∀ x : C _⦋0⦌,
          let m := rightMappingSpaceMap (pointSliceMap (evaluation x) a) v w
          mapπ₀ m s = mapπ₀ m t) → s = t)
    (n : WithBot (WithTop ℕ)) (h : ∀ x, IsNConnective n (f.map (evaluation x))) :
    IsNConnective n f := by
  cases n with
  | bot => trivial
  | coe n =>
    let := quasicategory_simplicialOvercategory (SSet.const b : Δ[0] ⟶ presheaves C)
    obtain ⟨q, s, ev, hq, hf, hx⟩ := exists_connectivityTests f
    apply (hf n).2
    refine ⟨(isEffectiveEpimorphism_iff f).2 fun x ↦ ((hx x n).1 (h x)).1, fun k hk ↦ ?_⟩
    obtain ⟨hb, hl, he⟩ := hq k
    obtain ⟨r⟩ := projected_section (ev k) (sphereCone_section (q k) hb hl (ev k) he)
    rw [← simplicialOvercategoryProjection_overcategoryVertex f] at hm
    exact hasFinalRelativeTruncation_of_split_of_components _ r (hm _)
      fun x ↦ ((hx x n).1 (h x)).2 k hk

end

end HigherToposTheory.presheaves
