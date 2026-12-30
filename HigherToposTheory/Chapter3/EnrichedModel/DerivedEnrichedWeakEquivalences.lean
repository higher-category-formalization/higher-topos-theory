module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedLaxPerfectness
public import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts

/-!
# Weak equivalences of enriched categories for the derived homotopy category

[HTT Definition A.3.2.1 and Remark A.3.2.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=875),
April 2017, printed p. 857, read with the derived right-lax homotopy category of an arbitrary
monoidal model category with cofibrant unit (the correction tracked in
[Hub #3356](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3356)).

The class `enrichedWeakEquivalencesAlong (DerivedMonoidalLocalization.homotopyBase V)` consists
of the functors inducing an equivalence of homotopy enrichments. If the weak equivalences
of the base are stable under filtered colimits, so is this class; if the base is moreover
combinatorial, the class is perfect.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [MonoidalModelPushoutProduct V] [IsCofibrant (𝟙_ V)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

local notation "Qd" => DerivedMonoidalLocalization.homotopyBase V

/-- HTT Definition A.3.2.1 for the derived homotopy category: a functor is a weak
equivalence exactly when it induces an equivalence of homotopy enrichments. -/
theorem enrichedWeakEquivalencesAlong_derived_iff {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) :
    enrichedWeakEquivalencesAlong Qd F ↔
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (LeanFormalizations.Quasicategories.enrichedFunctorTransport Qd F) :=
  (derivedEnrichedEquivalence_iff F).symm

variable [HasColimitsOfSize.{w,w} V]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorRight X)]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]

/-- HTT Remark A.3.2.3, first assertion: if the weak equivalences of the base are stable
under filtered colimits, then so are the weak equivalences of enriched categories. -/
theorem derivedEnrichedWeakEquivalences_isStableUnderFilteredColimits :
    (enrichedWeakEquivalencesAlong Qd).IsStableUnderFilteredColimits.{w,w} :=
  inferInstance

/-- HTT Remark A.3.2.3, second assertion: if the base is moreover combinatorial, the weak
equivalences of enriched categories form a perfect class (Definition A.2.6.12). -/
theorem derivedEnrichedWeakEquivalences_perfect [IsLocallyPresentable.{w} V]
    (I J : MorphismProperty V) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations V) (hJ : J.rlp = fibrations V) :
    IsPerfectMorphismClass.{w} (enrichedWeakEquivalencesAlong Qd) :=
  enrichedWeakEquivalencesAlong_perfect Qd I J hI hJ

end

end HigherToposTheory.EnrichedModel
