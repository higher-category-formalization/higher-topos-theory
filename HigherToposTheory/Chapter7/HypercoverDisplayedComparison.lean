module

public import HigherToposTheory.Chapter7.HypercoverColimitApex
public import HigherToposTheory.Chapter7.HypercoverSpaceReindexing
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Fixed-coefficient comparison on the original full DHI diagram

The chosen mate on the common bounded diagram determines the map out of the
original colimit. Restricting the original cone recovers the whole comparison
cylinder and evaluates it on the original radial simplices.
-/

public section

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.DerivedHypercoverColimit

open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HypercoverIndex CoherentHypercoverIndex HypercoverInitiality HypercoverDisplayedColimit
open CoskeletalHypercoverEffectivity.FiniteMatchingComparison (coneApex_restrict)
open FilteredDiagonalBaseChange (diagonalFunctor)

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

local notation "FullIndex" => IndexNerve (ObjectClass.all J X)

/-- The lifted same-universe opposite bounded index of the original full diagram. -/
abbrev BoundedCoefficientIndex : SSet.{u + 1} :=
  (SSet.uliftFunctor.{u + 1, u}).obj (SmallBoundedIndex (ObjectClass.all J X)).op

instance : FunctorToTypes.Small.{u} (BoundedCoefficientIndex J X) := by
  intro n
  change Small.{u} (ULift.{u + 1} (((SmallBoundedIndex (ObjectClass.all J X)).op).obj n))
  infer_instance

/-- The actual restriction of the full DHI coefficient diagram. -/
abbrev boundedCoefficientDiagram (K : KanCat.{u}) : BoundedCoefficientIndex J X ⟶ spaces.{u} :=
  smallOppositeInclusion J X ≫ coefficientDiagram J X K

/-- The canonical apex isomorphism for the full DHI coefficient diagram. -/
def fullToBoundedColimitIso (K : KanCat.{u})
    {q : simplicialRightCone (FullIndex).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q) :
    HomotopyCategory.mk (colimitConeApex q) ≅
      HomotopyCategory.mk ((spaceColimitFunctor (BoundedCoefficientIndex J X)).app (op ⦋0⦌)
        (coconeDiagramVertex (boundedCoefficientDiagram J X K))) :=
  restrictedColimitIso (smallOppositeInclusion J X) hq
    ((coefficient_colimit_reindex J X K q hq).2.2.mp hc)

/-- The chosen comparison on the original full DHI colimit reads back to the
entire bounded cylinder and to every original radial simplex over that index. -/
theorem exists_fullDisplayedComparison (K : KanCat.{u})
    {q : simplicialRightCone (FullIndex).op ⟶ spaces.{u}}
    (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
    {x : spaces.{u} _⦋0⦌} (H : SSet.Homotopy (boundedCoefficientDiagram J X K) (SSet.const x)) :
    let i := smallOppositeInclusion J X
    let r := simplicialRightConeFunctor.map i ≫ q
    let hr := colimitConeDiagram_restrict i q hq
    let B := BoundedCoefficientIndex J X
    ∃ e : Edge (colimitConeApex q) x,
      (homMk e = (fullToBoundedColimitIso J X K hq hc).hom ≫ homMk (comparisonEdge H)) ∧
      (homMk (displayedCocone r hr) ≫
        homMk ((e.ofEq (coneApex_restrict i q).symm rfl).map (diagonalFunctor B spaces.{u})) =
      homMk ((functorSimplicialSetEdgeEquiv _ _).symm H) ≫
        eqToHom (congrArg HomotopyCategory.mk (coconeDiagonal_eq_constVertex B spaces.{u} x).symm)) ∧
      ∀ j : B _⦋0⦌,
        homMk (displayedConeLeg q hq rfl (i.app (op ⦋0⦌) j)) ≫ homMk e =
          homMk (SliceClassification.homEdge H j) ≫
            eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex x j)) := by
  dsimp only
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((fullToBoundedColimitIso J X K hq hc).hom ≫ homMk (comparisonEdge H))
  have hcol := (coefficient_colimit_reindex J X K q hq).2.2.mp hc
  exact ⟨e, he,
    restrictedComparison_cocone (smallOppositeInclusion J X) hq hcol H e he,
    restrictedComparison_leg (smallOppositeInclusion J X) hq hcol H e he⟩

end

end HigherToposTheory.DerivedHypercoverColimit
