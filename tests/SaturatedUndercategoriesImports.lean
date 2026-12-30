module

import HigherToposTheory.Chapter5.SaturatedUndercategories

/-! Narrow-import API regression test for
`HigherToposTheory.Chapter5.SaturatedUndercategories` (HTT Lemma 5.5.5.11). -/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.LocalEquivalences (undercategoryEdge)
open scoped Simplicial

universe u

noncomputable section

-- Verify `@[expose]` definitional transparency through the narrow `module` import.
example {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌)
    (x : (simplicialUndercategory (SSet.const (X := Δ[0]) c)).HomotopyCategory) :
    undercategoryEdgeProp S c x = (undercategoryEdge (SSet.HomotopyCategory.objEquiv x) ∈ S) := rfl

example {C : SSet.{u}} (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) (c : C _⦋0⦌) :
    undercategoryFullSubcategory S c =
      fullSubcategory (simplicialUndercategory (SSet.const (X := Δ[0]) c))
        (undercategoryEdgeProp S c) := rfl

example : List Lean.Name := [
  ``HigherToposTheory.undercategoryEdgeProp,
  ``HigherToposTheory.undercategoryFullSubcategory,
  ``HigherToposTheory.mem_undercategoryFullSubcategory_vertex,
  ``HigherToposTheory.IsSaturated.undercategory_colimit,
  ``HigherToposTheory.IsSaturated.undercategoryOfEdges_colimit,
  ``HigherToposTheory.IsSaturated.undercategoryFullSubcategory_colimit_range,
  ``HigherToposTheory.IsSaturated.isStableUnderSmallColimits_undercategoryEdgeProp,
  ``HigherToposTheory.admitsSmallColimits_simplicialUndercategory,
  ``HigherToposTheory.IsSaturated.exists_colimitDiagram_undercategoryFullSubcategory,
  ``HigherToposTheory.IsSaturated.admitsSmallColimits_undercategoryFullSubcategory,
  ``HigherToposTheory.IsSaturated.isColimitDiagram_undercategoryFullSubcategory_iff,
  ``HigherToposTheory.IsSaturated.preservesSmallColimits_undercategoryFullSubcategory_ι]

end
