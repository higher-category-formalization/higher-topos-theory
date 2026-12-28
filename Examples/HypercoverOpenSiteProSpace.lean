module

public import Examples.HypercoverOpenSiteRefinement
public import HigherToposTheory.Chapter7.HypercoverOpenSiteProSpace

/-!
# The moving open-cover refinement in the hypercomplete shape presentation
-/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.ParticularPointSite.Example

open HypercoverIndex DerivedHypercoverColimit ToposShape

local notation "H" => ObjectClass.split topology wholeChart
local notation "I" => BoundedMappingIndex topology wholeChart

/-- The canonical comparison identifies the hypercomplete shape with a limit whose base
contains the original proper-cover refinement, acting by its actual geometric component map. -/
public theorem exists_movingOpenShapeProInterpretation :
    ∃ (q : simplicialLeftCone (I).op ⟶ proSpaces.{0})
      (i j : BoundedSplitHypercover.Index topology wholeChart)
      (e : decode H i ≅ resolvedCover) (f : decode H j ≅ identityCover),
      simplicialLeftConeDiagram.app (I).op ≫ q = openProDiagram ∧
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex (I).op) = boundedProVertex topology wholeChart ∧
      IsIso (homMk openShapeComparison) ∧
      (simplicialLeftConeDiagram.app (I).op ≫ q).app (op ⦋1⦌)
        ((opFunctorCompOpFunctorIso.app _).inv.app (op ⦋1⦌)
          (boundedRefinement topology wholeChart (e.hom ≫ coverRefinement ≫ f.inv))) =
        spacesToProSpaces.app (op ⦋1⦌)
          (spacesEdgeOfHom ((geometricKanIso e).hom ≫ geometricKanDiagram.map coverRefinement ≫
            (geometricKanIso f).inv)).edge ∧
      completedChartLabel leftLabel ≠ completedChartLabel rightLabel ∧
      (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel leftLabel) =
        (geometricKanDiagram.map coverRefinement).hom.app (op ⦋0⦌) (completedChartLabel rightLabel) := by
  obtain ⟨i, j, ⟨e⟩, ⟨f⟩⟩ := exists_boundedOpenCovers
  obtain ⟨q, hbase, hq, hapex, hshape, hedge⟩ :=
    exists_openShapeProInterpretation e f coverRefinement
  exact ⟨q, i, j, e, f, hbase, hq, hapex, hshape, hedge, geometricKanCover_moving⟩

end HigherToposTheory.HypercoverInitiality.ParticularPointSite.Example
