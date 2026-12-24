module

import all Examples.ColimitTransformations
import HigherToposTheory.Chapter6.InfinitySubobjects

/-! Witnesses for the subobject posets and the injectivity criterion for effective epimorphisms
(HTT Proposition 6.2.3.10 and Corollary 6.2.3.12).

- In any quasicategory with pullbacks, pulling back along `f` keeps the largest subobject, and
  pulling back along a composite agrees with the composite of pullbacks.
- The terminal quasicategory `Δ[0]` has pullbacks, universal colimits and colimits of every shape
  (the private helpers `hasUniversalColimitsOfShape_point` and `exists_isInfinityColimit_point` of
  `Examples/ColimitTransformations`, reached through `import all`). So all hypotheses of
  Proposition 6.2.3.10 and Corollary 6.2.3.12 are met there: both directions of the criterion and
  both parts of the corollary apply to the identity. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint)
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-- In a quasicategory with pullbacks, `f^* ⊤ = ⊤` and `(g ∘ f)^* = f^* ∘ g^*` on `Sub`. -/
example {C : SSet.{0}} [C.Quasicategory] (hp : IsCartesianFibration (arrowEndpoint C 1))
    {x y z : C _⦋0⦌} (f : SSet.Edge x y) (g : SSet.Edge y z) :
    InfinitySubobject.pullback hp f ⊤ = ⊤ ∧
      InfinitySubobject.pullback hp (f.comp g) =
        (InfinitySubobject.pullback hp f).comp (InfinitySubobject.pullback hp g) :=
  ⟨InfinitySubobject.pullback_top hp f, InfinitySubobject.pullback_comp hp
    (SSet.HomotopyCategory.homMk_comp_homMk (SSet.Edge.compStruct f g))⟩

/-- The vertex of the terminal quasicategory. -/
private abbrev pt : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

/-- In the terminal quasicategory the identity is an effective epimorphism, so pulling back along
it is injective on subobjects (Proposition 6.2.3.10, `⇒`). -/
example : Function.Injective (InfinitySubobject.pullback
    (hasUniversalColimitsOfShape_point (simplexCategoryNerve.{0}).op).1 (SSet.Edge.id pt)) :=
  InfinitySubobject.injective_pullback (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point (isEffectiveEpimorphism_id pt)

/-- In the terminal quasicategory the criterion of Proposition 6.2.3.10 holds for the identity. -/
example : IsEffectiveEpimorphism (SSet.Edge.id pt) ↔
    Function.Injective (InfinitySubobject.pullback
      (hasUniversalColimitsOfShape_point (simplexCategoryNerve.{0}).op).1 (SSet.Edge.id pt)) :=
  isEffectiveEpimorphism_iff_injective_pullback (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point

/-- In the terminal quasicategory both parts of Corollary 6.2.3.12 apply to the triangle
`id ∘ id = id`. -/
example : IsEffectiveEpimorphism (SSet.Edge.id pt) := by
  have hfgh : SSet.HomotopyCategory.homMk (SSet.Edge.id pt) ≫
      SSet.HomotopyCategory.homMk (SSet.Edge.id pt) =
        SSet.HomotopyCategory.homMk (SSet.Edge.id pt) := by
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id]
  have h₁ := isEffectiveEpimorphism_comp (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point hfgh (isEffectiveEpimorphism_id pt)
    (isEffectiveEpimorphism_id pt)
  exact isEffectiveEpimorphism_of_comp (hasUniversalColimitsOfShape_point _)
    exists_isInfinityColimit_point hfgh h₁

end

end HigherToposTheory.Examples
