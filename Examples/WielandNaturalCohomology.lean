module

import HigherToposTheory.Chapter7.WielandNaturalCohomology
import HigherToposTheory.Chapter7.PadicContinuousH2

/-! Naturality and connecting-map compatibility of the actual comparison,
on the original integral sheaf of the 3-adic group. -/

noncomputable section

open CategoryTheory Limits TopRep HigherToposTheory.WielandProfiniteSite
open HigherToposTheory.SheafCohomologyInjectiveComparison

namespace HigherToposTheory.Examples.WielandNaturalCohomology

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def coefficient : DiscreteIntegralRep 3 :=
  ⟨integralTrivialRep 3, inferInstance, fun a => by
    change Continuous (fun _ : ℤ_[3] => a)
    exact continuous_const⟩

private abbrev F := (discreteIntegralToAbelianSheaf 3).obj coefficient

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The degree-two comparison is natural for the actual negation map of the
integral abelian sheaf. -/
example (x : (Sheaf.functorH (wielandTopology 3) 2).obj F) :
    (wielandSheafContinuousCohomologyNatIso 3 2).hom.app F
      ((Sheaf.functorH (wielandTopology 3) 2).map (-𝟙 F) x) =
      (wielandStalkContinuousCohomologyFunctor 3 2).map (-𝟙 F)
        ((wielandSheafContinuousCohomologyNatIso 3 2).hom.app F x) :=
  ConcreteCategory.congr_hom ((wielandSheafContinuousCohomologyNatIso 3 2).hom.naturality (-𝟙 F)) x

set_option maxHeartbeats 1000000 in
/-- The actual connecting morphism of the original injective presentation in
degree one commutes with the natural comparison. -/
example :
    let S := wielandInjectivePresentationSequence F
    let hS := wielandInjectivePresentationSequence_shortExact F
    (sheafCohomologyDeltaFunctor (wielandTopology 3)).δ 1 hS ≫
        (wielandSheafContinuousCohomologyNatIso 3 2).hom.app S.X₁ =
      (wielandSheafContinuousCohomologyNatIso 3 1).hom.app S.X₃ ≫
        wielandStalkContinuousConnecting 1 hS :=
  wielandSheafContinuousCohomologyNatIso_comm_δ 1 (wielandInjectivePresentationSequence_shortExact F)

end HigherToposTheory.Examples.WielandNaturalCohomology
