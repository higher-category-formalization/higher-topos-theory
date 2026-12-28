module
import HigherToposTheory.Chapter1.DiscreteSpaces

import HigherToposTheory.Chapter7.ClassicalEtaleBifibrantCoefficientEdge
import all Examples.ClassicalEtalePostnikovNaturality

/-! The Boolean coefficient edge of the moving étale Čech chart in the bifibrant nerve. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SimplicialSelfEnrichment

open HigherToposTheory
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.HoyoisTestSpaceNaturality
open HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

noncomputable section

attribute [local instance] kanQuillenModelCategory

set_option backward.isDefEq.respectTransparency false in
example :
    let Y := discreteKan Bool
    let e := spacesEdgeOfHom boolFlip
    let s : BifibrantSimplicialNerve.{0} _⦋1⦌ :=
      kanBifibrantNerveIso.inv.app (op ⦋1⦌) e.edge
    e.edge ≠ (spacesEdgeOfHom (𝟙 Y)).edge ∧
      ∃ (h₀ : Y.obj = (ForgetEnrichment.to SSet (s.obj ⟨⟨0⟩⟩)).obj)
        (h₁ : Y.obj = (ForgetEnrichment.to SSet (s.obj ⟨⟨1⟩⟩)).obj),
        kanEdgeMap s = eqToHom h₀.symm ≫ boolFlip.hom ≫ eqToHom h₁ :=
  ⟨boolFlip_edge_ne_id,
    bifibrantInverseEdge_map_eq boolFlip _ (Iso.inv_hom_id_app_apply _ _ _)⟩

end
