module

import HigherToposTheory.Chapter5.LimitClosedSectionNonRepleteRefutation

/-!
# Concrete counterexample to the printed HTT Proposition 5.4.7.11 (Hub #3700)

At `u = 0`: the non-replete full subcategory `C ⊆ Ĉat∞` on the quasicategories isomorphic to
`coskZero A` with `|A| = 2 ^ 2 ^ k` satisfies (a)–(c), the projection
`coskZero (Fin 2) × Δ² ⟶ Δ²` satisfies (i)–(iii), and for `E = ∅` the section category `Y` is not
in `C` (it has `8` vertices), although `coskZero (Fin 2)` is.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.LocallyCocartesianSectionsNonRepleteCounterexample
open scoped Simplicial

namespace HigherToposTheory.Examples.LimitClosedSectionNonRepleteRefutation

/-- **Counterexample witness (Hub #3700).** Every hypothesis of the printed HTT Proposition
5.4.7.11 holds, `coskZero (Fin 2)` lies in `C`, and the conclusion `Y ∈ C` fails. -/
theorem example_counterexample :
    -- `coskZero (Fin 2)` is an object of `C`
    DoubleExponentialObj twoPoints.{0} ∧
    -- (a): limits exist in `C` and are preserved by `C ⊆ Ĉat∞`
    (∀ {K : SSet.{2}} (q : K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2})),
      ∃ g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2}),
        simplicialLeftConeDiagram.app K ≫ g = q ∧ IsLimitDiagram g) ∧
    (∀ {K : SSet.{2}} (g : simplicialLeftCone K ⟶ (doubleExponentialSubcategory.{0} : SSet.{2})),
      IsLimitDiagram (g ≫ doubleExponentialSubcategory.{0}.ι)) ∧
    -- (b)
    (∀ X : SSet.{1}, DoubleExponentialObj X →
      DoubleExponentialObj ((ihom (Δ[1] : SSet.{1})).obj X)) ∧
    -- (i) and (ii)
    categoricalFibrations counterexampleProjection.{0} ∧
    IsLocallyCocartesianFibration counterexampleProjection.{0} ∧
    (∀ s, DoubleExponentialObj (vertexSections counterexampleProjection.{0} s)) ∧
    -- the conclusion fails
    ¬ DoubleExponentialObj
      (edgeCocartesianSections counterexampleProjection.{0} ∅ : SSet.{1}) :=
  ⟨doubleExponentialObj_twoPoints,
    fun q ↦ exists_isLimitDiagram_doubleExponentialSubcategory q,
    fun g ↦ isLimitDiagram_comp_doubleExponentialSubcategory_ι g,
    fun _ hX ↦ doubleExponentialObj_ihom hX,
    categoricalFibrations_counterexampleProjection,
    isLocallyCocartesianFibration_counterexampleProjection,
    doubleExponentialObj_vertexSections,
    not_doubleExponentialObj_edgeCocartesianSections⟩

/-- The printed statement fails at `u = 0`. -/
theorem example_not_printed : ¬ PrintedLocallyCocartesianSectionsStatement.{0} :=
  not_printedLocallyCocartesianSectionsStatement

end HigherToposTheory.Examples.LimitClosedSectionNonRepleteRefutation
