module

public import HigherToposTheory.Chapter5.SaturatedOrdinaryNervePushout
public import HigherToposTheory.Chapter5.SaturatedOrdinaryNerveTransfinite

/-!
# Weak saturation in ordinary nerves

[HTT, Remark 5.5.5.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=504)
compares saturation in the nerve of a presentable category with ordinary weak
saturation. Each comparison uses the actual ordinary diagram, so the result
holds for any ordinary category: the closure conditions concern the colimits
that exist.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory

universe u w

/-- **HTT Remark 5.5.5.4.** The ordinary morphisms whose nerve edges
belong to a saturated class are weakly saturated in the sense of
HTT Definition A.1.2.2. The ordinal bound is the same bound used in
the saturated class's small-colimit condition. -/
theorem IsSaturated.ordinaryNerveMorphismProperty_isSourceWeaklySaturated
    {C : Type u} [SmallCategory C] {S : Set ((Δ[1] : SSet.{u}) ⟶ nerve C)}
    (hS : IsSaturated.{u, w} S) :
    IsSourceWeaklySaturated.{w} (ordinaryNerveMorphismProperty S) :=
  ⟨hS.ordinaryNerveMorphismProperty_isStableUnderCobaseChange,
    hS.ordinaryNerveMorphismProperty_isStableUnderSourceTransfiniteComposition,
    hS.ordinaryNerveMorphismProperty_isStableUnderRetracts⟩

end HigherToposTheory
