module

import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsCoveringMonos
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
# The plus construction inverts covering monomorphisms: examples

`CoveringSievePlus.plusInvertsCoveringMonos` holds for every Grothendieck topology. For the trivial
topology (HTT Example 6.2.2.2) it recovers `plusInvertsCoveringMonos_trivial`, which was proved
from the special fact that the covering monomorphisms are equivalences. For an arbitrary topology it
supplies the filler of HTT Remark 6.2.2.15 by a second route, and gives a second reduction of HTT
Proposition 6.2.2.7, to the stability of the transfinite plus construction. The proposition itself is
proved for every topology, without that hypothesis, by
`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PlusInvertsCoveringMonos

variable {C : SSet.{u}} [C.Quasicategory]

/-- For the trivial topology, the plus construction inverts the covering monomorphisms, by the
general theorem. -/
theorem plusInvertsCoveringMonos_trivial_of_general :
    PlusInvertsCoveringMonos (trivialInfinityGrothendieckTopology C) :=
  CoveringSievePlus.plusInvertsCoveringMonos _

/-- For every topology, the filler of HTT Remark 6.2.2.15, from the inversion of the covering
monomorphisms. -/
theorem plusFiller_of_general (J : InfinityGrothendieckTopology C) : PlusFiller J :=
  plusFiller_of_plusInvertsCoveringMonos (CoveringSievePlus.plusInvertsCoveringMonos J)

/-- For every topology, HTT Proposition 6.2.2.7 from the stability of the transfinite plus
construction alone, through the inversion of the covering monomorphisms. -/
theorem of_plusStable (J : InfinityGrothendieckTopology C) {κ : Cardinal.{u}}
    (hS : PlusStable J κ) :
    IsTopologicalReflectiveSubcategory.{u + 1, u} (siteSheafProperty J) ∧
      IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_plusStable_of_plusInverts hS
    (CoveringSievePlus.plusInvertsCoveringMonos J)

end HigherToposTheory.Examples.PlusInvertsCoveringMonos
