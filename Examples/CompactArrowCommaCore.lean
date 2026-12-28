module

public import Examples.CompactArrowPointComma
public import HigherToposTheory.Chapter7.CompactArrowCommaCore

/-! The Cartesian core retains the original transport of the compact four-point arrow to the
empty parameter, with its original map to the three-point test space. -/

public section

open CategoryTheory MonoidalClosed Opposite Limits SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The moving transport in the strict comma lifts to its Cartesian core over the same base
edge and retains the original compact arrow and target test. -/
theorem moving_cartesian_comma_core :
    ∃ e : (Δ[1] : SSet.{1}) ⟶ compactArrowCommaCore F,
      e ≫ compactArrowCommaCoreBase F = baseChange ∧
      stdSimplex.δ (0 : Fin 2) ≫ e ≫ (cartesianEdgeSubcomplex
        (compactArrowPointCommaBase Y F)).ι = y ∧
      (compactArrowPointCommaSource Y F).app (op ⦋0⦌)
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e ≫ (cartesianEdgeSubcomplex
          (compactArrowPointCommaBase Y F)).ι)) ≠ A := by
  obtain ⟨e, ht, hb, he, _, hm, _⟩ := moving_cartesian_transport
  let p := compactArrowPointCommaBase Y F
  let hCart := isCartesianFibration_compactArrowPointCommaBase isInfinityTopos_spaces F
  have hRange : Subcomplex.range e ≤ cartesianEdgeSubcomplex p := by
    apply range_le_cartesianEdgeSubcomplex e
    intro a
    rcases stdSimplex_one_edge_cases a with ha | rfl
    · exact hCart.isCartesianEdge_comp_of_apply_eq a ha e
    · simpa only [Category.id_comp] using he
  let e₀ := Subcomplex.lift e hRange
  have hE : e₀ ≫ (cartesianEdgeSubcomplex p).ι = e := Subcomplex.lift_ι _ _
  refine ⟨e₀, ?_, ?_, ?_⟩
  · change e₀ ≫ (cartesianEdgeSubcomplex p).ι ≫ p = _
    rwa [← Category.assoc, hE]
  · rwa [hE]
  · rwa [hE]

/-- The two actual parameter fibers in the moving transport have the original strict cores. -/
theorem moving_cartesian_comma_cores :
    Nonempty (pullback (compactArrowCommaCoreBase F) (SSet.const (X := Δ[0]) V) ≅
      (equivalenceCore (pullback (compactArrowPointCommaBase Y F)
        (SSet.const (X := Δ[0]) V)) : SSet.{1})) ∧
    Nonempty (pullback (compactArrowCommaCoreBase F) (SSet.const (X := Δ[0]) U) ≅
      (equivalenceCore (pullback (compactArrowPointCommaBase Y F)
        (SSet.const (X := Δ[0]) U)) : SSet.{1})) :=
  ⟨⟨compactArrowCommaCoreFiberIso isInfinityTopos_spaces F V⟩,
    ⟨compactArrowCommaCoreFiberIso isInfinityTopos_spaces F U⟩⟩

end

end HigherToposTheory.Examples.CompactArrowPointComma
