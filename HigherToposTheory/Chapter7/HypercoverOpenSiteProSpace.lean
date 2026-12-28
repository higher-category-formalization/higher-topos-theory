module

public import HigherToposTheory.Chapter7.HypercoverOpenSiteRefinement
public import HigherToposTheory.Chapter7.BoundedHypercoverShapeEquivalence
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.BoundedHypercoverProSpace

/-!
# The geometric refinement in the native pro-space presentation
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.ParticularPointSite

open HypercoverIndex DerivedHypercoverColimit
open HoyoisTestSpaceNaturality HoyoisFullDHI StrictHypercoverMapping ToposShape

noncomputable section

local notation "H" => ObjectClass.split topology wholeChart
local notation "I" => BoundedMappingIndex topology wholeChart

/-- The whole space is terminal on the ordinary open site. -/
def terminalWhole : IsTerminal wholeChart :=
  IsTerminal.ofUniqueHom (fun U ↦ homOfLE (show U ≤ wholeChart from fun _ _ ↦ Set.mem_univ _))
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- The stage diagram of corepresentable pro-spaces in the native limit cone. -/
def openProDiagram : (I).op ⟶ proSpaces.{0} :=
  (opFunctorCompOpFunctorIso.app _).hom ≫ boundedToSpaces topology wholeChart ≫ spacesToProSpaces

set_option backward.isDefEq.respectTransparency false in
/-- The original pro-space limit has the same apex as the canonical varying comparison. -/
theorem exists_openProLimit :
    ∃ q : simplicialLeftCone (I).op ⟶ proSpaces.{0},
      simplicialLeftConeDiagram.app (I).op ≫ q = openProDiagram ∧
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex (I).op) = boundedProVertex topology wholeChart := by
  let F := boundedMappingFunctor topology wholeChart
  let c := boundedMappingCone topology wholeChart
  have hF : colimitConeApex c = functionSpaceVertexEquiv _ _ F :=
    (Equiv.apply_symm_apply _ _).symm
  obtain ⟨q, hbase, hq, hapex⟩ := exists_limitDiagram_of_corepresentableCocone
    (opFunctor.map (boundedToSpaces topology wholeChart)) c
    (boundedMappingCone_base topology wholeChart)
    (isColimitDiagram_boundedMappingCone topology wholeChart)
    (isProSpace_boundedMappingFunctor topology wholeChart) hF
  refine ⟨q, ?_, hq, hapex⟩
  rw [hbase, openProDiagram, ← Category.assoc]
  exact congrArg (· ≫ spacesToProSpaces)
    (opFunctorCompOpFunctorIso.hom.naturality (boundedToSpaces topology wholeChart))

set_option backward.isDefEq.respectTransparency false in
/-- On the original refinement the native pro-space diagram is the corepresentable image
of the completed geometric component map, with the original stage identifications. -/
theorem openProDiagram_geometricRefinement
    {i j : BoundedSplitHypercover.Index topology wholeChart} {a b : OpenHypercover}
    (e : decode H i ≅ a) (f : decode H j ≅ b) (r : a ⟶ b) :
    openProDiagram.app (op ⦋1⦌) ((opFunctorCompOpFunctorIso.app _).inv.app (op ⦋1⦌)
      (boundedRefinement topology wholeChart (e.hom ≫ r ≫ f.inv))) =
      spacesToProSpaces.app (op ⦋1⦌)
        (spacesEdgeOfHom ((geometricKanIso e).hom ≫ geometricKanDiagram.map r ≫
          (geometricKanIso f).inv)).edge := by
  change spacesToProSpaces.app (op ⦋1⦌) ((boundedToSpaces topology wholeChart).app (op ⦋1⦌)
    (((opFunctorCompOpFunctorIso.app _).inv ≫ (opFunctorCompOpFunctorIso.app _).hom).app
      (op ⦋1⦌) _)) = _
  rw [Iso.inv_hom_id]
  exact congrArg (spacesToProSpaces.app (op ⦋1⦌)) (boundedToSpaces_geometricRefinement e f r)

/-- The particular-point instance of the same directed comparison as in the varying theorem. -/
def openShapeComparison :
    let A := fixedGlobalSectionsSiteData topology
    Edge (toposShape (namedGlobalSections topology terminalWhole A.a A.L A.ha A.hL A.haLex A.hLLex))
      (boundedProVertex topology wholeChart) :=
  let A := fixedGlobalSectionsSiteData topology
  boundedActualProComparison topology terminalWhole A.a A.L A.ha A.hL A.haLex A.hLLex

theorem openShapeComparison_isIso : IsIso (homMk openShapeComparison) :=
  boundedActualProComparison_isIso_of_site topology terminalWhole

/-- The canonical comparison identifies the hypercomplete shape with the limit whose
base contains the given original refinement of geometric open-chart hypercovers. -/
theorem exists_openShapeProInterpretation
    {i j : BoundedSplitHypercover.Index topology wholeChart} {a b : OpenHypercover}
    (e : decode H i ≅ a) (f : decode H j ≅ b) (r : a ⟶ b) :
    ∃ q : simplicialLeftCone (I).op ⟶ proSpaces.{0},
      simplicialLeftConeDiagram.app (I).op ≫ q = openProDiagram ∧
      IsLimitDiagram q ∧
      q.app (op ⦋0⦌) (simplicialLeftConeVertex (I).op) = boundedProVertex topology wholeChart ∧
      IsIso (homMk openShapeComparison) ∧
      (simplicialLeftConeDiagram.app (I).op ≫ q).app (op ⦋1⦌)
        ((opFunctorCompOpFunctorIso.app _).inv.app (op ⦋1⦌)
          (boundedRefinement topology wholeChart (e.hom ≫ r ≫ f.inv))) =
        spacesToProSpaces.app (op ⦋1⦌)
          (spacesEdgeOfHom ((geometricKanIso e).hom ≫ geometricKanDiagram.map r ≫
            (geometricKanIso f).inv)).edge := by
  obtain ⟨q, hbase, hq, hapex⟩ := exists_openProLimit
  exact ⟨q, hbase, hq, hapex, openShapeComparison_isIso,
    hbase.symm ▸ openProDiagram_geometricRefinement e f r⟩

end
end HigherToposTheory.HypercoverInitiality.ParticularPointSite
