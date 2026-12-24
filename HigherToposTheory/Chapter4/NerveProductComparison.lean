module

public import HigherToposTheory.Chapter4.NerveHomotopyTheorems

/-!
# The nerve of a product of categories

The comparison `nerveProdComparison C E : N(C) × N(E) ⟶ N(C × E)` of
`HigherToposTheory.Chapter4.NerveHomotopyTheorems` pairs two chains. It is an isomorphism, whose
inverse composes a chain of `C × E` with the two projections (`isIso_nerveProdComparison`).
It carries the diagonal of `N(C)` to the nerve of the diagonal functor `C ⥤ C × C`
(`lift_id_id_comp_nerveProdComparison`).
-/

public section

open CategoryTheory
open CartesianMonoidalCategory (lift)

universe u

namespace HigherToposTheory

variable (C : Type u) [Category.{u} C]

/-- The comparison `N(C) × N(E) ⟶ N(C × E)` is an isomorphism. Its inverse composes a chain of
`C × E` with the two projections. -/
instance isIso_nerveProdComparison (E : Type u) [Category.{u} E] :
    IsIso (nerveProdComparison C E) := by
  refine ⟨{ app _ := ↾fun x ↦ (x ⋙ CategoryTheory.Prod.fst C E, x ⋙ CategoryTheory.Prod.snd C E)
            naturality _ _ _ := rfl }, ?_, ?_⟩ <;>
  · refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app,
      NatTrans.id_app, ConcreteCategory.id_apply]
    rfl

/-- The diagonal of `N(C)` followed by the comparison `N(C) × N(C) ⟶ N(C × C)` is the nerve of
the diagonal functor. -/
theorem lift_id_id_comp_nerveProdComparison :
    lift (𝟙 (nerve C)) (𝟙 (nerve C)) ≫ nerveProdComparison C C = nerveMap (Functor.diag C) := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  rfl

end HigherToposTheory
