module

public import HigherToposTheory.Chapter7.WielandFiniteSite
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence

import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits

/-!
# Internal zero-truncation for Wieland's two sites

For [HTT Warning 7.2.2.31](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
April 2017, p. 736, apply Proposition 6.2.2.7 to the original orbit site and
the finite-action site. Under the ordinary-site comparisons, restriction
along the orbits identifies the two categories of internally zero-truncated
sheaves. The finite-action site also admits finite limits, so Lemma 6.4.5.6
applies there. The full comparison of space-valued sheaves and 1-localicity
of the original orbit topos remain open here.
-/

@[expose] public section

noncomputable section

open CategoryTheory SSet
open HigherToposTheory.OrdinarySiteInternalTruncation

namespace HigherToposTheory.WielandProfiniteSite

variable (p : ℕ) [Fact p.Prime]

/-- The topology of jointly surjective sieves on the nerve of the small finite-action site. -/
def finiteInfinityTopology : InfinityGrothendieckTopology (nerve (FiniteSite p)) :=
  (infinityGrothendieckTopologyNerveEquiv (FiniteSite p)).symm (finiteTopology p)

/-- Sheaves of spaces on the finite-action site. -/
abbrev finiteInfinitySheaves : SSet.{1} := SiteSheaves.sheavesOnSite (finiteInfinityTopology p)

/-- The finite-action presentation meets the finite-limit hypothesis of Lemma 6.4.5.6. -/
theorem isLocalic_finiteInfinitySheaves : IsLocalic.{0, 1} 1 (finiteInfinitySheaves p) :=
  isLocalic_sheavesOnSite (n := 1) (isNCategory_one_nerve (FiniteSite p))
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (finiteInfinityTopology p)

/-- The internal comparison on the original orbit site, with its site-topos
hypothesis discharged using Proposition 6.2.2.7. -/
def internalOrbitSheavesEquiv :
    (truncatedObjects 0 (wielandInfinitySheaves p : SSet.{1}) : SSet.{1}).HomotopyCategory ≌
      Sheaf (wielandTopology p) (Type 0) :=
  internalOrdinarySiteEquivalence (WielandObj p) (wielandTopology p)
    ⟨isInfinityTopos_sheavesOnSite _, isGeometricPushforward_sheavesOnSite_ι _⟩

/-- Internally zero-truncated sheaves on the original site give the ordinary
topos of continuous p-adic actions in HTT Warning 7.2.2.31. -/
def internalOrbitSheavesEquivContinuousZpSet :
    (truncatedObjects 0 (wielandInfinitySheaves p : SSet.{1}) : SSet.{1}).HomotopyCategory ≌
      ContinuousZpSet.{0} p :=
  (internalOrbitSheavesEquiv p).trans (wielandSheafEquivContinuousZpSet p)

/-- The internal comparison on the finite-action site. -/
def internalFiniteSheavesEquiv :
    (truncatedObjects 0 (finiteInfinitySheaves p) : SSet.{1}).HomotopyCategory ≌
      Sheaf (finiteTopology p) (Type 0) :=
  internalOrdinarySiteEquivalence (FiniteSite p) (finiteTopology p)
    ⟨isInfinityTopos_sheavesOnSite _, isGeometricPushforward_sheavesOnSite_ι _⟩

/-- Compare the two internal zero-truncations via restriction of ordinary sheaves. -/
def internalFiniteSheavesEquivOrbit :
    (truncatedObjects 0 (finiteInfinitySheaves p) : SSet.{1}).HomotopyCategory ≌
      (truncatedObjects 0 (wielandInfinitySheaves p : SSet.{1}) : SSet.{1}).HomotopyCategory :=
  (internalFiniteSheavesEquiv p).trans
    ((finiteSiteSheafEquiv p).trans (internalOrbitSheavesEquiv p).symm)

/-- In ordinary sheaves the comparison acts by restriction along the actual
orbit inclusion, naturally in the internally zero-truncated sheaf. -/
def internalFiniteSheavesEquivOrbitIso :
    (internalFiniteSheavesEquivOrbit p).functor ⋙ (internalOrbitSheavesEquiv p).functor ≅
      (internalFiniteSheavesEquiv p).functor ⋙
        (orbitInclusion p).sheafPushforwardContinuous (Type 0) (wielandTopology p)
          (finiteTopology p) :=
  Functor.isoWhiskerLeft ((internalFiniteSheavesEquiv p).functor ⋙ (finiteSiteSheafEquiv p).functor)
    (internalOrbitSheavesEquiv p).counitIso

end HigherToposTheory.WielandProfiniteSite

end
