module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedRecognitionWithFiltration
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedSmallGeneration

/-!
# The model category of enriched categories

[HTT Proposition A.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=876)
applies the perfect-class recognition theorem to small enriched categories.
The proof constructs the actual sequential word filtration for enriched
walking-arrow pushouts. The accessibility argument tests each original
hom map and retains the two inverse equations on the localized object
isomorphisms that witness essential surjectivity.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory

namespace HigherToposTheory.EnrichedModel

universe w u

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [IsLocallyPresentable.{w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  [ModelCategory V]
  [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  {I : Type w} {A B : I → V}

/-- HTT Proposition A.3.2.4. The original weak equivalences and the
specified walking-arrow cofibrations give a left proper combinatorial
model structure on small enriched categories. The base generators, base
homs, enriched object sets and filtered shapes use the small universe.
The objects of the base category can live in a separate universe. -/
theorem exists_enrichedModelCategory (i : ∀ k, A k ⟶ B k)
    (J : MorphismProperty V) [IsSmall.{w} J]
    (hI : weakSaturation.{w} (ofHoms i) = cofibrations V)
    (hJ : J.rlp = fibrations V)
    (allCofibrant : ∀ X : V, IsCofibrant X)
    (pushoutProduct_cofibration : ∀ P Q : Arrow V, Cofibration P.hom →
      Cofibration Q.hom → Cofibration (P □ Q).hom)
    (pushoutProduct_weakEquivalence_left : ∀ P Q : Arrow V, Cofibration P.hom →
      Cofibration Q.hom → WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (pushoutProduct_weakEquivalence_right : ∀ P Q : Arrow V, Cofibration P.hom →
      Cofibration Q.hom → WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom) :
    letI : (weakEquivalences V).IsMonoidal :=
      weakEquivalences_isMonoidal_of_pushoutProduct allCofibrant
        pushoutProduct_weakEquivalence_left pushoutProduct_weakEquivalence_right
    IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) ∧
    IsSmall.{w} (sourceCofibrationGenerators i) ∧
    ∃ M : ModelCategory (EnrichedCat.{w,u,w} V), letI := M
      IsLeftProper (EnrichedCat.{w,u,w} V) ∧
      cofibrations _ = weakSaturation.{w} (sourceCofibrationGenerators i) ∧
      weakEquivalences _ = enrichedWeakEquivalences V ∧
      fibrations _ = (weakSaturation.{w} (sourceCofibrationGenerators i) ⊓
        enrichedWeakEquivalences V).rlp ∧
      ∃ (J' : MorphismProperty (EnrichedCat.{w,u,w} V)) (_ : IsSmall.{w} J'),
        trivialCofibrations _ = weakSaturation.{w} J' := by
  let : (weakEquivalences V).IsMonoidal :=
    weakEquivalences_isMonoidal_of_pushoutProduct allCofibrant
      pushoutProduct_weakEquivalence_left pushoutProduct_weakEquivalence_right
  refine ⟨EnrichedCocompleteness.locallyPresentable,
    enrichedGenerators_small.{w,w,u,w} A B i, ?_⟩
  apply recognize_of_accessible i allCofibrant pushoutProduct_cofibration hI
  have hI' : (ofHoms i).rlp = trivialFibrations V := by
    rw [← rlp_weakSaturation.{w}, hI, cofibrations_rlp]
  exact enrichedWeakEquivalences_accessible (ofHoms i) J hI' hJ allCofibrant

end HigherToposTheory.EnrichedModel
