module

public import Examples.CompactArrowCommaCore
public import HigherToposTheory.Chapter7.CompactArrowCommaRepresentation

import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-! A single representative compares the section spaces over the moving empty-to-point
parameter edge and over both of its actual endpoints. -/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse sectionSpaceFunctor
  sectionSpacePostcomposeNatTrans)
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactArrowPointComma

noncomputable section

/-- The same representative gives a homotopy equivalence over the original moving transport
and commutes with both of its endpoint restrictions. -/
theorem moving_compact_comma_core_section_restriction :
    ∃ (x : compactArrowCommaCore F _⦋0⦌)
      (m : rightFibrationBaseSlice (compactArrowCommaCoreBase F) x ⟶
        Over.mk (compactArrowCommaCoreBase F)),
      let P := (rightFibrationBaseSlice (compactArrowCommaCoreBase F) x).hom
      let Q := compactArrowCommaCoreBase F
      let α := sectionSpacePostcomposeNatTrans P Q m.left m.w
      let B := Over.mk baseChange
      HasSimplicialHomotopyInverse (α.app (op B)) ∧
        ∀ i : Fin 2,
          let k : Over.mk (stdSimplex.δ i ≫ baseChange) ⟶ B :=
            Over.homMk (stdSimplex.δ i) rfl
          HasSimplicialHomotopyInverse (α.app (op (Over.mk (stdSimplex.δ i ≫ baseChange)))) ∧
            (sectionSpaceFunctor P).map k.op ≫
              α.app (op (Over.mk (stdSimplex.δ i ≫ baseChange))) =
            α.app (op B) ≫ (sectionSpaceFunctor Q).map k.op := by
  obtain ⟨x, m, hm⟩ :=
    exists_compactArrowCommaCore_naturalSectionEquivalence isInfinityTopos_spaces F
  refine ⟨x, m, hm _, fun i ↦ ⟨hm _, ?_⟩⟩
  exact (sectionSpacePostcomposeNatTrans _ _ m.left m.w).naturality
    ((Over.homMk (stdSimplex.δ i) rfl :
      Over.mk (stdSimplex.δ i ≫ baseChange) ⟶ Over.mk baseChange)).op

end

end HigherToposTheory.Examples.CompactArrowPointComma
