module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscretePostnikov
public import HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
import all HigherToposTheory.Chapter7.BoundedHypercoverSourceTransport
import all HigherToposTheory.Chapter7.BoundedHypercoverVaryingCospan
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import HigherToposTheory.Chapter7.HypercoverCoherentFixedCospanReadback

/-! The split colimit used by the native comparison reads back at the
original bounded test vertex, with the specified split comparison edge. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.HoyoisFullDHI HigherToposTheory.HoyoisLocalizedComparison
open HigherToposTheory.HoyoisTestSpaceNaturality HigherToposTheory.HypercoverDisplayedColimit
open HigherToposTheory.DerivedHypercoverColimit HigherToposTheory.SliceClassification
open HigherToposTheory.FilteredDiagonalBaseChange
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 700000 in
/-- At a Kan test the native split mate and the comparison defining
`etaleShapeComparison` use the same arrow under the original apex readback. -/
theorem exists_disjointSplitApexReadback (Y : KanCat.{u}) :
    let J := smallAffineTopology K
    let X := smallAffineTerminal K
    let hX := smallAffineTerminalIsTerminal K
    let A := fixedGlobalSectionsSiteData J
    let z := value A.M A.dM (X := X) Y
    let F := namedShape J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    let H := boundedActualCoefficientCylinder J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    let N := boundedNaturalComparison J hX A.a A.L A.ha A.hL A.haLex A.hLLex H
    ∃ (q : simplicialRightCone (comparisonIndex J X) ⟶ spaces.{u})
      (hq : colimitConeDiagram q = strictDiagram Y),
      IsColimitDiagram q ∧
      ∃ (d : Edge (colimitConeApex q) z)
        (s : HomotopyCategory.mk (colimitConeApex q) ≅
          HomotopyCategory.mk ((boundedMappingFunctor J X).app (op ⦋0⦌) (spaces.ofKan Y)))
        (t : HomotopyCategory.mk (F.app (op ⦋0⦌) (spaces.ofKan Y)) ≅ HomotopyCategory.mk z),
        s.hom ≫ homMk (homEdge N (spaces.ofKan Y)) ≫ t.hom = homMk d ∧
          ∀ j : (comparisonIndex J X) _⦋0⦌,
            homMk (displayedConeLeg q hq rfl j) ≫ homMk d =
              homMk (homEdge (comparisonCylinder (X := X) A.M A.dM A.hMcof A.hMw Y) j) ≫
                eqToHom (congrArg HomotopyCategory.mk (constMap_app_vertex z j)) := by
  let J := smallAffineTopology K
  let X := smallAffineTerminal K
  let hX := smallAffineTerminalIsTerminal K
  let A := fixedGlobalSectionsSiteData J
  obtain ⟨_, _, _, _, R, _, _⟩ := exists_fixedCoherentCospanReadback J X A.M A.I
    A.hMcof A.hMw A.hIcof A.hIw A.dM A.dI Y A.a A.L A.ha A.hL A.F A.hF hX A.haLex A.hLLex
  have hSquare := actualFixedDiagramSquare_of_cospan J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    A.M A.dM A.hMcof A.hMw Y R
  let H₀ := comparisonCylinder (X := X) A.M A.dM A.hMcof A.hMw Y
  obtain ⟨q, hq, hc, d, _, hD, hlegs⟩ := exists_splitDisplayedComparison J X H₀
  obtain ⟨t, s, h⟩ := boundedActualComponent_originalSplit J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    A.M A.dM A.hMcof A.hMw Y hq hc d hD hSquare
  refine ⟨q, hq, hc, d, s.symm, t, ?_, hlegs⟩
  rw [h, Iso.symm_hom, Iso.inv_hom_id_assoc]

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
