module

public import HigherToposTheory.Chapter7.SmallEtaleLimitSite
public import HigherToposTheory.Chapter7.OrdinarySiteInternalTruncation
public import HigherToposTheory.Chapter6.LocalicSheafEquivalence

import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits

/-!
# The 1-localic étale ∞-topos of an arbitrary scheme

The nerve of the small finite-limit presentation carries the induced étale topology.
The Book's ordinary-site construction gives a 1-localic ∞-topos whose internally
zero-truncated objects recover the ordinary étale sheaves on the original scheme.
This is the 1-localic ∞-topos appearing at the start of
[HTT Example 7.1.6.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=733).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory SSet
open HigherToposTheory.OrdinarySiteInternalTruncation

namespace HigherToposTheory.SmallEtaleLimitSite

universe u

variable (X : Scheme.{u})

/-- The étale topology transferred to the nerve of the small presentation. -/
def infinityTopology : InfinityGrothendieckTopology (nerve (Site X)) :=
  (infinityGrothendieckTopologyNerveEquiv (Site X)).symm (topology X)

/-- The ∞-topos of space-valued étale sheaves presented by the small site. -/
abbrev spaceSheaves : SSet.{u + 1} :=
  SiteSheaves.sheavesOnSite (infinityTopology X)

/-- The finite-limit presentation exhibits the space-valued étale sheaves as 1-localic. -/
theorem isLocalic_spaceSheaves : IsLocalic.{u, u + 1} 1 (spaceSheaves X) :=
  isLocalic_sheavesOnSite (isNCategory_one_nerve (Site X))
    FunctorFilteredColimits.admitsFiniteColimits_op_nerve (infinityTopology X)

/-- Internally zero-truncated sheaves recover the set-valued sheaves of the actual étale site. -/
def internalZeroEquiv :
    (truncatedObjects 0 (spaceSheaves X) : SSet.{u + 1}).HomotopyCategory ≌
      Sheaf X.smallEtaleTopology (Type u) :=
  (internalOrdinarySiteEquivalence (Site X) (topology X)
    ⟨isInfinityTopos_sheavesOnSite _, isGeometricPushforward_sheavesOnSite_ι _⟩).trans
      (restrictSheaves X).symm

end HigherToposTheory.SmallEtaleLimitSite
