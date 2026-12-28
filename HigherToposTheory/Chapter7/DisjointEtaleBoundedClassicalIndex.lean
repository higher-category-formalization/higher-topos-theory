module

public import HigherToposTheory.Chapter7.DisjointEtaleCompletedClassicalIndex
public import HigherToposTheory.Chapter7.BoundedOrdinaryCofinal
public import HigherToposTheory.Chapter7.HypercoverFixedCospanReadback

/-! The ordinary filtered reindexing of the opposite classical diagram uses the
same bounded hypercovers as the original reindexing of the mapping cone. -/

public noncomputable section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HoyoisLocalizedComparison HigherToposTheory.HoyoisTestSpaceNaturality
open HigherToposTheory.HypercoverIndex
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]
variable {P : Type u} [PartialOrder P]

/-- The very same lifted poset map used to reindex the original bounded mapping
cone, followed by the inclusion into the completed opposite nerve. -/
def classicalOrdinaryReindex
    (i : nerve P ⟶ (SmallBoundedIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))).op) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ⟶ comparisonIndex (smallAffineTopology K) (smallAffineTerminal K) :=
  boundedOrdinaryReindex i ≫ boundedInclusionOp (smallAffineTopology K) (smallAffineTerminal K)

omit [∀ i, IsSepClosed (K i)] in
theorem classicalOrdinaryReindex_isCofinal
    {i : nerve P ⟶ (SmallBoundedIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))).op}
    (hi : IsCofinal i) : IsCofinal (classicalOrdinaryReindex K i) :=
  (isCofinal_boundedOrdinaryReindex hi).comp (coherent_small_op_cofinal _)

/-- Pull the opposite classical diagram back to the very same ordinary filtered
index. Passing to its opposite gives the cofiltered direction of the classical diagram. -/
def ordinaryClassicalSchemeComponentDiagram
    (i : nerve P ⟶ (SmallBoundedIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))).op) :
    ((SSet.uliftFunctor.{u + 1, u}).obj (nerve P)).HomotopyCategory ⥤ KanHomotopyCategory.{u}ᵒᵖ :=
  mapHomotopyCategory (classicalOrdinaryReindex K i) ⋙ completedClassicalSchemeComponentDiagram K

omit [∀ i, IsSepClosed (K i)] in
/-- A cofinal poset parametrization exists in the original site universe. -/
theorem exists_classicalOrdinaryReindex :
    ∃ (P : Type u) (_ : PartialOrder P)
      (i : nerve P ⟶ (SmallBoundedIndex (ObjectClass.split (smallAffineTopology K) (smallAffineTerminal K))).op),
      CategoryTheory.IsFiltered P ∧ IsCofinal (classicalOrdinaryReindex K i) := by
  obtain ⟨P, hP, i, hFiltered, hi⟩ := exists_boundedOrdinaryCofinal (smallAffineTopology K) (smallAffineTerminal K)
  exact ⟨P, hP, i, hFiltered, classicalOrdinaryReindex_isCofinal K hi⟩

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
