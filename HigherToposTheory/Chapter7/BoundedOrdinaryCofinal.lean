module

public import HigherToposTheory.Chapter7.HypercoverMappingFunctor
public import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered

/-!
# Ordinary filtered reindexing of the bounded hypercover mapping diagram

The cofinal map is chosen in the site universe, into the opposite of the original
bounded nerve. Its lift lands in the index of the actual coherent mapping diagram.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality

universe u

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

/-- HTT 5.3.1.18 applied before the universe lift. Arrows index the reverse of
hypercover refinements, as required for a diagram of maps into a coefficient. -/
theorem exists_boundedOrdinaryCofinal :
    ∃ (P : Type u) (_ : PartialOrder P) (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op),
      CategoryTheory.IsFiltered P ∧ IsCofinal i := by
  obtain ⟨P, hP, i, hFilt, hi⟩ := exists_cofinal_filteredPoset_of_cardinal_le
    (D := ULift.{u} ℕ) (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J X)) (by simp)
  exact ⟨P, hP, i, isFiltered_nerve_iff_ordinary.1 hFilt, hi⟩

variable {J X} {P : Type u} [PartialOrder P]

/-- Lifting the map into the small opposite gives the map into the opposite
of the lifted bounded nerve. The lift commutes definitionally with reversal. -/
@[expose] noncomputable def boundedOrdinaryReindex (i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ BoundedMappingIndex J X :=
  (SSet.uliftFunctor.{u + 1, u}).map i

theorem isCofinal_boundedOrdinaryReindex
    {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} (hi : IsCofinal i) :
    IsCofinal (boundedOrdinaryReindex i) :=
  (isCofinal_cofinalLift_iff.{u, u + 1} i).2 hi

/-- Restriction preserves and reflects colimits of the supplied cone,
including the evaluation of the actual bounded mapping cone. -/
theorem boundedOrdinaryReindex_isColimitDiagram_iff {D : SSet.{u + 1}} [D.Quasicategory]
    {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op} (hi : IsCofinal i)
    (q : simplicialRightCone (BoundedMappingIndex J X) ⟶ D) :
    IsColimitDiagram (simplicialRightConeFunctor.map (boundedOrdinaryReindex i) ≫ q) ↔
      IsColimitDiagram q :=
  (isCofinal_boundedOrdinaryReindex hi).isColimitDiagram_reindex_iff q

end HigherToposTheory.HypercoverInitiality
