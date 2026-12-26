module

public import HigherToposTheory.Chapter4.ConstantConeMappingSpace
public import HigherToposTheory.Chapter2.PathSpaceTruncation
public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter2.NCategoryTruncation
public import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
public import HigherToposTheory.Chapter5.FreeCocompletionProperty
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The mapping spaces of a small quasicategory with all ambient colimits

For the fixed-universe, all-shapes instance of HTT Corollary 5.3.6.10,
apply the universal property of a colimit of a constant diagram to its own
mapping complex as indexing shape. Thinness of the homotopy category then
implies that the identity of this complex is homotopic to a constant whenever
the complex has a vertex.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.AllShapes

/-- A colimit of the constant diagram at `x` represents the components of the
entire function space into the cylinder mapping complex. -/
noncomputable def constantDiagramMapClassesEquiv {D K : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) (q : simplicialRightCone K ⟶ D)
    (hq : colimitConeDiagram q = SSet.const x) (hc : IsColimitDiagram q) :
    (simplicialMapClasses K).obj (cylinderMappingFiber x y) ≃
      (HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk y) := by
  let a := colimitConeApex q
  let := cylinderMappingFiber_kanComplex x y
  let := cylinderMappingFiber_kanComplex a y
  let := leftMappingSpace_kanComplex a y
  let f := constantConeMappingSpaceComposition q hq y
  have hf := (isColimitDiagram_iff_constantConeMappingSpaceComposition q hq).1 hc y
  have hg := (isIso_toKanHomotopyCategory_map_iff_of_kan (leftMappingSpaceToCylinderFiber a y)).2
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a y)
  exact (Equiv.ofBijective (mapπ₀ f)
    (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory f hf)).symm.trans
      ((Equiv.ofBijective (mapπ₀ (leftMappingSpaceToCylinderFiber a y))
        (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory _ hg)).trans
        (cylinderMappingFiberComponentsEquiv a y))

/-- It suffices to have a single colimit at `x` indexed by its mapping
complex into `y`, and thinness only for maps from this colimit into `y`. -/
theorem rightMappingSpace_negOne_of_selfIndexedColimit {D : SSet.{u}} [D.Quasicategory]
    (x y : D _⦋0⦌) (q : simplicialRightCone (cylinderMappingFiber x y) ⟶ D)
    (hq : colimitConeDiagram q = SSet.const x) (hc : IsColimitDiagram q)
    (hthin : Subsingleton (HomotopyCategory.mk (colimitConeApex q) ⟶ HomotopyCategory.mk y)) :
    IsHomotopyTruncated (-1) (HigherToposTheory.rightMappingSpace x y) := by
  let M := cylinderMappingFiber x y
  let : M.KanComplex := cylinderMappingFiber_kanComplex x y
  apply (isHomotopyTruncated_rightMappingSpace_iff_cylinderMappingFiber (-1) x y).2
  apply isHomotopyTruncated_neg_one_iff.2
  classical
  by_cases empty : IsEmpty (M _⦋0⦌)
  · exact Or.inl (nonempty_isInitial_iff_isEmpty.2 empty)
  obtain ⟨v⟩ := not_isEmpty_iff.mp empty
  right
  let t := stdSimplex.isTerminalObj₀.from M
  let s : (Δ[0] : SSet.{u}) ⟶ M := SSet.const v
  refine ⟨s, (simplicialMapClass_eq_iff_homotopy (t ≫ s) (𝟙 M)).1 ?_, ?_⟩
  · exact (constantDiagramMapClassesEquiv x y q hq hc).injective (Subsingleton.elim _ _)
  · let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    rw [stdSimplex.isTerminalObj₀.hom_ext (s ≫ t) (𝟙 _)]
    exact (simplicialMapClass_eq_iff_homotopy _ _).1 rfl


end HigherToposTheory.AllShapes
