module

public import HigherToposTheory.Chapter1.DiagramModelStructures
public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleInjectiveReplacement

import Mathlib.CategoryTheory.Adjunction.Whiskering
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Bounded injective lifting tests in the enlarged universe

The fixed-rank form of the diagram saturation argument applies at a lifted
original rank. It supplies the detecting family needed for injective
replacement in [HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923).
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

universe w v u u'

namespace HigherToposTheory

set_option backward.isDefEq.respectTransparency false in
/-- An enlarged model with a bounded family of generating trivial cofibrations
has injective lifting tests on each original-small shape. The lifted rank is
chosen above the base rank, the cardinality of the indexing arrows, and `ℵ₀`.
The bounds are on every value of the endpoint diagrams of the actual tests. -/
theorem exists_injectiveFibrationGenerators_at_lifted_rank
    {K : Type w} [SmallCategory K] {A : Type u} [Category.{max w v} A] [ModelCategory A]
    (μ : Cardinal.{w}) [Fact (Cardinal.lift.{v} μ).IsRegular]
    [IsCardinalLocallyPresentable A (Cardinal.lift.{v} μ)]
    (G : MorphismProperty A) [IsSmall.{max w v} G]
    (hG : trivialCofibrations A = weakSaturation.{max w v} G)
    (hEndpoints : ∀ a : G.toSet,
      IsCardinalPresentable a.val.left (Cardinal.lift.{v} μ) ∧
        IsCardinalPresentable a.val.right (Cardinal.lift.{v} μ)) :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular) (_ : Fact (Cardinal.lift.{v} κ).IsRegular),
      μ ≤ κ ∧ ∃ (H : MorphismProperty (K ⥤ A)) (_ : IsSmall.{max w v} H),
        H.rlp = injectiveFibrations K A ∧ H ≤ (trivialCofibrations A).functorCategory K ∧
          ∀ a : H.toSet, ∀ k : K,
            IsCardinalPresentable (a.val.left.obj k) (Cardinal.lift.{v} κ) ∧
              IsCardinalPresentable (a.val.right.obj k) (Cardinal.lift.{v} κ) := by
  let κ : Cardinal.{w} := Order.succ (max (max μ (Cardinal.mk (Arrow K))) Cardinal.aleph0)
  have hregular : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have hμκ : μ ≤ κ :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  let θ := Cardinal.lift.{v} κ
  have hθregular : Fact θ.IsRegular := ⟨Cardinal.IsRegular.lift hregular.out⟩
  have hμθ : Cardinal.lift.{v} μ ≤ θ := Cardinal.lift_le.2 hμκ
  have hω : Cardinal.aleph0 < θ := by
    rw [← Cardinal.lift_aleph0.{v, w}]
    exact Cardinal.lift_lt.2 ((le_max_right _ _).trans_lt (Order.lt_succ _))
  let := IsCardinalLocallyPresentable.of_le A hμθ
  let J := AsSmall.{v} K
  let e : J ≌ K := AsSmall.equiv.{w, w, v}.symm
  let eArrow : Arrow J ≃ Arrow K :=
    { toFun := e.functor.mapArrow.obj
      invFun := e.inverse.mapArrow.obj
      left_inv := fun ⟨⟨a⟩, ⟨b⟩, ⟨f⟩⟩ ↦ rfl
      right_inv := fun ⟨a, b, f⟩ ↦ rfl }
  have hK : HasCardinalLT (Arrow K) κ := (hasCardinalLT_iff_cardinal_mk_lt _ _).2
    ((le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt (Order.lt_succ _)))
  have hJ : HasCardinalLT (Arrow J) θ := (hasCardinalLT_iff_of_equiv eArrow θ).2
    ((hasCardinalLT_lift_iff _ _).2 hK)
  obtain ⟨T, _, hSat, hT⟩ := exists_diagramWeakSaturationGenerators_at_rank J θ hω hJ G
    (fun a ↦ ⟨isCardinalPresentable_monotone A hμθ _ (hEndpoints a).1,
      isCardinalPresentable_monotone A hμθ _ (hEndpoints a).2⟩)
  have hRlp : T.rlp = injectiveFibrations J A := by
    rw [← rlp_weakSaturation.{max w v}, hSat, ← hG, ← injectiveTrivialCofibrations_eq]
    rfl
  let H := ofHoms (fun a : T.toSet ↦ Functor.whiskerLeft e.inverse a.val.hom)
  have hTriv : H ≤ (trivialCofibrations A).functorCategory K := by
    rintro _ _ _ ⟨a⟩ k
    rw [hG]
    exact ((hT a.val.hom).1 (T.le_isoClosure _ a.prop)).2.2 (e.inverse.obj k)
  have hDetect : H.rlp ≤ injectiveFibrations K A := by
    intro X Y p hp
    have hp' : injectiveFibrations J A (Functor.whiskerLeft e.functor p) := by
      rw [← hRlp]
      intro F P t ht
      have hmem : H (Functor.whiskerLeft e.inverse t) :=
        ofHoms.mk (⟨Arrow.mk t, ht⟩ : T.toSet)
      exact ((e.toAdjunction.whiskerLeft A).hasLiftingProperty_iff t p).1
        (hp _ hmem)
    exact injectiveFibrations_whiskerLeft_of_adjunction e.symm.toAdjunction hp'
  have hDetect' : injectiveFibrations K A ≤ H.rlp := by
    rw [injectiveFibrations, injectiveTrivialCofibrations_eq]
    exact antitone_rlp hTriv
  refine ⟨κ, hregular, hθregular, hμκ, H, inferInstance, le_antisymm hDetect hDetect', hTriv, ?_⟩
  rintro ⟨⟨X, Y, f⟩, hf⟩ k
  change H f at hf
  obtain ⟨a⟩ := hf
  have ha := (hT a.val.hom).1 (T.le_isoClosure _ a.prop)
  let := ha.1
  let := ha.2.1
  exact ⟨isCardinalPresentable_eval J θ hJ (e.inverse.obj k) a.val.left,
    isCardinalPresentable_eval J θ hJ (e.inverse.obj k) a.val.right⟩

namespace EnrichedModel

attribute [local instance] enrichedCategory

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S'] (F : S ⥤ S') [F.Monoidal]
  [ModelCategory (EnrichedCat.{w, u, w} S)]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]
  {K : Type w} [SmallCategory K]
  [HasLimitsOfShape K (EnrichedCat.{max w v, u', max w v} S')]
  [HasColimitsOfSize.{w, w} (EnrichedCat.{w, u, w} S)]
  [PreservesColimitsOfSize.{w, w} (changeBaseLift.{w, v} F)]

/-- Bounded generating trivial cofibrations of the enlarged enriched model
supply the diagram lifting tests. A shared presentable core and reflection
of trivial cofibrations descend the tests and give a replacement whose map
is a weak equivalence on strict limits. -/
theorem changeBaseLift_exists_replacement_of_boundedModelGenerators
    (hF : F.FullyFaithful)
    (μ : Cardinal.{w}) [Fact (Cardinal.lift.{v} μ).IsRegular]
    [IsCardinalLocallyPresentable (EnrichedCat.{max w v, u', max w v} S') (Cardinal.lift.{v} μ)]
    (G : MorphismProperty (EnrichedCat.{max w v, u', max w v} S')) [IsSmall.{max w v} G]
    (hG : trivialCofibrations _ = weakSaturation.{max w v} G)
    (hEndpoints : ∀ a : G.toSet,
      IsCardinalPresentable a.val.left (Cardinal.lift.{v} μ) ∧
        IsCardinalPresentable a.val.right (Cardinal.lift.{v} μ))
    (Q : ObjectProperty (EnrichedCat.{max w v, u', max w v} S'))
    [ObjectProperty.Small.{max w v} Q]
    (hStrong : Q.IsStrongGenerator)
    (hPresentable : Q ≤ isCardinalPresentable _ (Cardinal.lift.{v} μ))
    (hImage : Q ≤ (changeBaseLift.{w, v} F).essImage)
    (hReflect : (trivialCofibrations _).inverseImage (changeBaseLift.{w, v} F) ≤ trivialCofibrations _)
    (P : K ⥤ EnrichedCat.{w, u, w} S) (hP : IsInjectivelyFibrant P) :
    ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F),
      WeakEquivalence (limMap T.hom) := by
  obtain ⟨κ, _, _, hμκ, H, _, hH, hTriv, hBound⟩ :=
    exists_injectiveFibrationGenerators_at_lifted_rank (K := K) μ G hG hEndpoints
  let L := changeBaseLift.{w, v} F
  let ff := fullyFaithful_changeBaseLift.{w, v} F hF
  have hCore := isCardinalPresentable_le_essImage_of_strongGenerator L ff κ Q hStrong
    (fun a ha ↦ isCardinalPresentable_monotone _ (Cardinal.lift_le.2 hμκ) _ (hPresentable a ha))
    hImage
  have hLift := diagramGenerators_le_map_of_pointwise_essImage L ff H hReflect hTriv
    (fun g k ↦ ⟨hCore _ (hBound g k).1, hCore _ (hBound g k).2⟩)
  exact changeBaseLift_exists_replacement_of_sharedGenerators F ff H hH.le hLift P hP

end EnrichedModel

end HigherToposTheory
