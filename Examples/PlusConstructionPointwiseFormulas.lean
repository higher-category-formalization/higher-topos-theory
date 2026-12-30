module

import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionKanEdges

/-!
# Evaluating `π_*` at a sieve with an initial member

HTT Remark 6.2.2.10 computes `(π_* F)(C, C⁽⁰⁾_{/C})` as a limit over the sieve. When the
diagram shape `(C⁽⁰⁾_{/C})ᵒᵖ` has an initial vertex `x₀`, for example the identity of `C` in the
maximal sieve, the limit is the value at `x₀`: the cone edge from `(π_* F)(C, C⁽⁰⁾_{/C})` to
`F(x₀)` is an equivalence of spaces. This is the identification used in HTT Remark 6.2.2.13.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.CoveringSievePlus
open scoped Simplicial

namespace HigherToposTheory.Examples.PlusConstructionPointwiseFormulas

universe u

/-- At a sieve whose diagram shape has an initial vertex `x₀`, the limit cone computing
`(π_* F)(y)` has an invertible edge from its apex `(π_* F)(y)` to `F(x₀)`. -/
example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves (plusSite J)) _⦋0⦌) (y : (covInfinityCat J) _⦋0⦌)
    [((SSet.uliftFunctor.{u + 1, u}).obj ((coverObjectSieve J y).subcomplex : SSet.{u}).op).Quasicategory]
    {x₀ : ((SSet.uliftFunctor.{u + 1, u}).obj ((coverObjectSieve J y).subcomplex : SSet.{u}).op) _⦋0⦌}
    (hx₀ : LeanFormalizations.Quasicategories.IsInitial _ x₀) :
    ∃ c : simplicialLeftCone ((SSet.uliftFunctor.{u + 1, u}).obj
        ((coverObjectSieve J y).subcomplex : SSet.{u}).op) ⟶ spaces.{u},
      simplicialLeftConePoint.app _ ≫ c = SSet.const
        ((presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) F)).app (op ⦋0⦌)
          (ULift.up (opObjEquiv.symm y))) ∧
      IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        ((simplicialJoinStdIso.{u + 1} 0 0).inv ≫
          simplicialLeftConeFunctor.map (SSet.const x₀) ≫ c)))) := by
  obtain ⟨c, -, hpt, hlim⟩ := exists_limitDiagram_projectionRightExtension_sieve J F y
  exact ⟨c, hpt, isIso_homMk_of_isLimitDiagram_initial hx₀ c hlim⟩

end HigherToposTheory.Examples.PlusConstructionPointwiseFormulas
