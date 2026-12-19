module

public import HigherToposTheory.Chapter4.ColimitSectionCriterion
public import HigherToposTheory.Chapter4.PointedEvaluationTriangles

/-!
# The section test for colimit cones of spaces

The representable section criterion and the pointed Yoneda equivalence
identify the colimit property with the section test into the mapping
right fibrations of [HTT Proposition 3.3.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=237).
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Restriction into the mapping right fibrations with targets the actual
pointed fibres detects whether a cone of spaces is colimiting. -/
theorem isColimitDiagram_iff_pointedMappingSectionRestriction {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ spaces.{u}) :
    IsColimitDiagram q ↔ ∀ y : spaces.{u} _⦋0⦌, HasSimplicialHomotopyInverse
      (sectionSpaceRestriction (simplicialRightConeDiagram.app K)
        (mappingRightFibration pointedSpacesProjection (pointedSpaceFiber y)).hom q) := by
  refine (isColimitDiagram_iff_representableSectionRestriction (B := K) q).trans ?_
  exact forall_congr' (fun y ↦ sectionSpaceRestriction_equivalence_iff_of_sectionEquivalence
    (pointedMappingYoneda y) (pointedMappingYoneda_sectionEquivalence y) q
    (simplicialRightConeDiagram.app K))

/-- The implication (3) → (1) of HTT Proposition 3.3.4.5 for the actual
pullback of pointed spaces. -/
theorem isColimitDiagram_of_geometric_pointedBaseInclusion {K : SSet.{u + 1}}
    (q : simplicialRightCone K ⟶ spaces.{u})
    (h : simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd pointedSpacesProjection q) (simplicialRightConeDiagram.app K))) :
    IsColimitDiagram q := by
  apply (isColimitDiagram_iff_pointedMappingSectionRestriction q).2
  intro y
  let : (pointedSpaceFiber y).KanComplex := pointedSpaceFiber_kan y
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (rlp_monomorphisms_mappingRightSectionRestriction_rightCone_of_geometric
      pointedSpacesProjection leftFibrations_pointedSpacesProjection q h)

/-- For a filtered strict Kan cocone, a geometric weak equivalence from the
ordinary simplicial colimit implies that the associated cone of spaces is
colimiting. -/
theorem isColimitDiagram_strictKanCoconeNerve_of_geometric {D : Type u} [SmallCategory D]
    [CategoryTheory.IsFiltered D] {F : D ⥤ SSet.{u}}
    (c : Limits.Cocone F) (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex)
    (h : simplicialGeometricWeakEquivalences (Limits.colimit.desc F c)) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) := by
  exact isColimitDiagram_of_geometric_pointedBaseInclusion _
    ((simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_iff_colimit_desc c hF hc).2 h)

end HigherToposTheory
