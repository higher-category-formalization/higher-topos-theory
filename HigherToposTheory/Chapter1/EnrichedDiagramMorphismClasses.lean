module

public import HigherToposTheory.Chapter1.EnrichedDiagramLimits
public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Adjunction
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall

/-!
# Morphism classes on enriched diagrams

HTT Definition A.3.3.1, PDF p. 888. The three componentwise predicates use
the original target morphisms. The two lifting classes use squares and lifts
of enriched natural transformations.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u v c a h

namespace HigherToposTheory.EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {C : Type c} [EnrichedCategory V C] {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory V A]

/-- A property of maps evaluated at all objects of the enriched index. -/
def componentwise (P : MorphismProperty A) : MorphismProperty (EnrichedFunctorCategory V C A) :=
  fun _ _ f ↦ ∀ x : C, P (component f x)

theorem componentwise_inf (P Q : MorphismProperty A) :
    componentwise (V := V) (C := C) (P ⊓ Q) = componentwise P ⊓ componentwise Q := by
  ext F G f
  exact forall_and

instance (P : MorphismProperty A) [P.HasTwoOutOfThreeProperty] :
    (componentwise (V := V) (C := C) P).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg x := by simpa using P.comp_mem _ _ (hf x) (hg x)
  of_precomp f g hf hfg x :=
    P.of_precomp _ _ (hf x) (by simpa only [component_comp] using hfg x)
  of_postcomp f g hg hfg x :=
    P.of_postcomp _ _ (hg x) (by simpa only [component_comp] using hfg x)

instance (P : MorphismProperty A) [P.IsStableUnderRetracts] :
    (componentwise (V := V) (C := C) P).IsStableUnderRetracts where
  of_retract f hf x := P.of_retract (f.map (evaluation x)) (hf x)

section ModelClasses

variable [ModelCategory A]

/-- Injective cofibrations are componentwise cofibrations. -/
abbrev injectiveCofibrations : MorphismProperty (EnrichedFunctorCategory V C A) :=
  componentwise (cofibrations A)

/-- Projective fibrations are componentwise fibrations. -/
abbrev projectiveFibrations : MorphismProperty (EnrichedFunctorCategory V C A) :=
  componentwise (fibrations A)

/-- Weak equivalences are componentwise weak equivalences in either structure. -/
abbrev diagramWeakEquivalences : MorphismProperty (EnrichedFunctorCategory V C A) :=
  componentwise (weakEquivalences A)

/-- Injective fibrations lift on the right against injective trivial cofibrations. -/
def injectiveFibrations : MorphismProperty (EnrichedFunctorCategory V C A) :=
  (injectiveCofibrations ⊓ diagramWeakEquivalences).rlp

/-- Projective cofibrations lift on the left against projective trivial fibrations. -/
def projectiveCofibrations : MorphismProperty (EnrichedFunctorCategory V C A) :=
  (projectiveFibrations ⊓ diagramWeakEquivalences).llp

end ModelClasses

section EvaluationLifting

variable (F : C → A ⥤ EnrichedFunctorCategory V C A)
  (adj : ∀ x, F x ⊣ evaluation x)

include adj in
/-- Evaluation transfers a right lifting test against the image under its left adjoint. -/
theorem componentwise_rlp_le (P : MorphismProperty A)
    (hP : ∀ x, P ≤ (componentwise (V := V) (C := C) P).inverseImage (F x)) :
    (componentwise (V := V) (C := C) P).rlp ≤ componentwise P.rlp := by
  intro U W p hp x X Y i hi
  exact ((adj x).hasLiftingProperty_iff i p).1 (hp _ (hP x i hi))

/-- Free images of a generating family in the actual category of enriched diagrams. -/
def evaluationGenerators (P : MorphismProperty A) :
    MorphismProperty (EnrichedFunctorCategory V C A) :=
  ofHoms (fun s : C × P.toSet ↦ (F s.1).map (P.homFamily s.2))

instance (P : MorphismProperty A) [IsSmall.{c} P] : IsSmall.{c} (evaluationGenerators F P) := by
  unfold evaluationGenerators
  infer_instance

include adj in
/-- Lifting against free generating maps is equivalent to the componentwise right lifting
property against the generating maps of the target. -/
theorem evaluationGenerators_rlp (P : MorphismProperty A) :
    (evaluationGenerators F P).rlp = componentwise P.rlp := by
  ext U W p
  constructor
  · intro hp x X Y i hi
    exact ((adj x).hasLiftingProperty_iff i p).1
      (hp _ (ofHoms.mk ((x, ⟨Arrow.mk i, hi⟩) : C × P.toSet)))
  · intro hp X Y i hi
    obtain ⟨⟨x, g⟩⟩ := hi
    exact ((adj x).hasLiftingProperty_iff (P.homFamily g) p).2 (hp x _ g.prop)

end EvaluationLifting

end HigherToposTheory.EnrichedFunctorCategory
