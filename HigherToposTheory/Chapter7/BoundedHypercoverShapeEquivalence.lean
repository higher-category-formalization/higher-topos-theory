module
public import HigherToposTheory.Chapter7.BoundedHypercoverNativeReceiver

import all HigherToposTheory.Chapter7.BoundedHypercoverNativeReceiver
import HigherToposTheory.Chapter7.HypercoverCoherentFixedCospanReadback
import HigherToposTheory.Chapter7.HypercoverSplitGlobalSectionsRecognition

/-! Apply fixed Kan equivalence to the same edge used in the varying comparison. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HoyoisDegreeZero HoyoisFullDHI SliceClassification
open HypercoverInitiality HoyoisEquivalenceRecognition StrictHypercoverMapping ToposShape

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Equivalence of the canonical original fixed mate at every Kan test suffices
for equivalence of the directed pro-space comparison on the original site. -/
public theorem boundedActualProComparison_isIso_of_originalFullComparison
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X) :
    let A := fixedGlobalSectionsSiteData J
    (∀ K : KanCat.{u}, IsIso (homMk (originalFullComparison A.M A.hMcof A.hMw A.dM (X := X) K))) →
      IsIso (homMk (boundedActualProComparison J hX A.a A.L A.ha A.hL A.haLex A.hLLex)) := by
  dsimp only
  intro hMate
  let A := fixedGlobalSectionsSiteData J
  apply boundedActualProComparison_isIso_of_fixedTests J hX A.a A.L A.ha A.hL A.haLex A.hLLex
  intro K
  obtain ⟨_, _, _, _, R, _, _⟩ := exists_fixedCoherentCospanReadback J X A.M A.I
    A.hMcof A.hMw A.hIcof A.hIw A.dM A.dI K A.a A.L A.ha A.hL A.F A.hF hX A.haLex A.hLLex
  have hSquare := actualFixedDiagramSquare_of_cospan J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    A.M A.dM A.hMcof A.hMw K R
  obtain ⟨_, _, b, hb, q, hq, hc, _, _, _, _, _, _, _, _, _, g, _, _, r, hr, hrCol, d, hD, _, hClass⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison_of_site J X hX K
  obtain ⟨j, hj⟩ := nativeGlobalSections_eq_fullSplitMate A.M A.dM A.hMcof A.hMw K hq hc hr hrCol d hD hClass
  have hB : IsIso (homMk b) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.edge))) b (SSet.yonedaEquiv.apply_symm_apply b.edge) hb
  have hG : IsIso (homMk g) := by
    rw [hj]
    have := hMate K
    infer_instance
  obtain ⟨s, t, h⟩ := boundedActualComponent_nativeFromOriginalSplit J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    A.M A.dM A.hMcof A.hMw K hSquare hq hc hr hrCol d hD b hb g hClass
  exact isIso_homMk_of_lifted_square _ s t g h hG

set_option backward.isDefEq.respectTransparency false in
/-- On an ordinary site with a terminal object, the directed comparison
from the hypercomplete shape to the bounded hypercover pro-space is invertible. -/
public theorem boundedActualProComparison_isIso_of_site
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C} (hX : IsTerminal X) :
    let A := fixedGlobalSectionsSiteData J
    let e : Edge (toposShape (namedGlobalSections J hX A.a A.L A.ha A.hL A.haLex A.hLLex))
        (boundedProVertex J X) :=
      boundedActualProComparison J hX A.a A.L A.ha A.hL A.haLex A.hLLex
    IsIso (homMk e) := by
  dsimp only
  apply boundedActualProComparison_isIso_of_originalFullComparison J hX
  intro K
  let A := fixedGlobalSectionsSiteData J
  obtain ⟨_, _, b, e, hb, ⟨triangle⟩, _, he⟩ :=
    exists_joinedBookGlobalSections_equivalence A.M A.I A.hMcof A.hMw A.hIcof A.hIw A.dM A.dI
      A.F A.hF A.heF A.a A.L A.ha A.hL hX A.haLex A.hLLex K
  let m := originalFullComparison A.M A.hMcof A.hMw A.dM (X := X) K
  have : IsIso (homMk b) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm b.edge))) b
      (SSet.yonedaEquiv.apply_symm_apply b.edge) hb
  have hE : IsIso (homMk e) :=
    isIso_homMk_of_edge_eq (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) e
      (SSet.yonedaEquiv.apply_symm_apply e.edge) he
  have : IsIso (homMk m ≫ homMk b) := by
    rw [SSet.HomotopyCategory.homMk_comp_homMk triangle]
    exact hE
  exact IsIso.of_isIso_comp_right (homMk m) (homMk b)

end HigherToposTheory.HoyoisTestSpaceNaturality
