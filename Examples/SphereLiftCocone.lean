module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesTopologicalLocalization
import HigherToposTheory.Chapter6.TopologicalLocalizations.PresheafUniversalColimits
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.SlicePullbackCocones
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
# Sphere folds of monomorphisms and HTT Proposition 6.2.2.7: examples

- The pullback of an identity of presheaves along itself has an equivalence as structure map, by
  `SlicePullback.isIso_overVertexEdgeStruct_functor_of_isMonomorphism`.
- Every covering monomorphism of the trivial topology (HTT Example 6.2.2.2) has sphere base changes,
  and HTT Proposition 6.2.2.7 holds for the trivial topology and for every other topology with no
  hypotheses.
-/

open CategoryTheory SSet HigherToposTheory
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SphereLiftCocone

variable {C : SSet.{u}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- The pullback of the identity of a presheaf `t` along itself has an equivalence as structure
map. -/
theorem isIso_pullback_id (t : (presheaves C) _⦋0⦌) :
    let P := (nonempty_slicePullback (presheaves_arrowTarget_isCartesianFibration C)
      (Edge.id t)).some
    IsIso (homMk (overVertexEdgeStruct t (P.functor.app (Opposite.op ⦋0⦌)
      (overcategoryVertex (Edge.id t))))) :=
  SlicePullback.isIso_overVertexEdgeStruct_functor_of_isMonomorphism
    (presheaves_arrowTarget_isCartesianFibration C) _
    (isMonomorphism_of_isIso _ (by rw [HomotopyCategory.homMk_id]; infer_instance))

/-- The covering monomorphisms of the trivial topology have sphere base changes. -/
theorem sphereBaseChange_trivial {i : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C}
    (hi : i ∈ coveringMonos (trivialInfinityGrothendieckTopology C)) (n : ℕ) :
    SphereBaseChange i n :=
  sphereBaseChange_of_mem_coveringMonos _ hi n

/-- HTT Proposition 6.2.2.7 for the trivial topology. -/
theorem trivial :
    IsTopologicalReflectiveSubcategory.{u + 1, u}
        (siteSheafProperty (trivialInfinityGrothendieckTopology C)) ∧
      IsInfinityTopos.{u, u + 1}
        (siteSheaves (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves _

/-- HTT Proposition 6.2.2.7 for an arbitrary topology: `Shv(C)` is an ∞-topos. -/
theorem isInfinityTopos (J : InfinityGrothendieckTopology C) :
    IsInfinityTopos.{u, u + 1} (siteSheaves J : SSet.{u + 1}) :=
  isInfinityTopos_siteSheaves J

end HigherToposTheory.Examples.SphereLiftCocone
