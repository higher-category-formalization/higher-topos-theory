module

public import HigherToposTheory.Chapter1.HomotopyLimitRestriction
public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import Mathlib.CategoryTheory.Whiskering

import HigherToposTheory.Appendix.TerminalExtension

/-!
# Shared lifting tests for injective replacement after enlargement

For an original-small shape, a fully faithful enlargement transports
injective fibrancy whenever the enlarged injective fibrations can be tested
against images of original objectwise trivial cofibrations. In this case the
replacement map used in the universe comparison for
[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923)
is the identity.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra

namespace HigherToposTheory

variable {K M N : Type*} [Category* K] [Category* M] [Category* N]
  [ModelCategory M] [ModelCategory N]

/-- An injectively fibrant diagram remains fibrant after a fully faithful
change of target if the target's lifting tests descend to objectwise trivial
cofibrations in the source diagram category. -/
theorem isInjectivelyFibrant_whiskerRight_of_sharedGenerators
    (L : M ⥤ N) (hL : L.FullyFaithful) (G : MorphismProperty (K ⥤ N))
    (hTest : G.rlp ≤ injectiveFibrations K N)
    (hLift : G ≤ (injectiveCofibrations K M ⊓ diagramWeakEquivalences K M).map
      ((Functor.whiskeringRight K M N).obj L))
    {P : K ⥤ M} (hP : IsInjectivelyFibrant P) : IsInjectivelyFibrant (P ⋙ L) := by
  let tM := Functor.isTerminalConst K (terminalIsTerminal (C := M))
  let tN := Functor.isTerminalConst K (terminalIsTerminal (C := N))
  refine hTest (tN.from (P ⋙ L)) ?_
  intro X Y i hi
  obtain ⟨X₀, Y₀, i₀, hi₀, ⟨e⟩⟩ := hLift i hi
  apply (HasLiftingProperty.iff_of_arrow_iso_left e _).1
  apply (TerminalExtension.hasLiftingProperty_iff_surjective_precomp _ _ tN).2
  let W : (K ⥤ M) ⥤ (K ⥤ N) := (Functor.whiskeringRight K M N).obj L
  let ff : W.FullyFaithful := hL.whiskeringRight K
  intro a
  obtain ⟨b, hb⟩ := (TerminalExtension.hasLiftingProperty_iff_surjective_precomp
    i₀ (tM.from P) tM).1 (hP i₀ hi₀) (ff.preimage a)
  refine ⟨W.map b, ?_⟩
  change i₀ ≫ b = ff.preimage a at hb
  change W.map i₀ ≫ W.map b = a
  rw [← W.map_comp, hb, ff.map_preimage]

namespace EnrichedModel

universe w v u u'

attribute [local instance] enrichedCategory

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S'] (F : S ⥤ S') [F.LaxMonoidal]
  [ModelCategory (EnrichedCat.{w, u, w} S)]
  [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]
  {J : Type w} [SmallCategory J]
  [HasLimitsOfShape J (EnrichedCat.{max w v, u', max w v} S')]

/-- Shared injective lifting tests give the actual replacement required by
`changeBaseLift_preservesHomotopyLimit_of_compatibleReplacements`. Its
comparison on strict limits is a weak equivalence. -/
theorem changeBaseLift_exists_replacement_of_sharedGenerators
    (hF : (changeBaseLift.{w, v} F).FullyFaithful)
    (G : MorphismProperty (J ⥤ EnrichedCat.{max w v, u', max w v} S'))
    (hTest : G.rlp ≤ injectiveFibrations J (EnrichedCat.{max w v, u', max w v} S'))
    (hLift : G ≤ (injectiveCofibrations J (EnrichedCat.{w, u, w} S) ⊓
        diagramWeakEquivalences J (EnrichedCat.{w, u, w} S)).map
      ((Functor.whiskeringRight J _ _).obj (changeBaseLift.{w, v} F)))
    (P : J ⥤ EnrichedCat.{w, u, w} S) (hP : IsInjectivelyFibrant P) :
    ∃ T : InjectiveFibrantReplacement (P ⋙ changeBaseLift.{w, v} F),
      WeakEquivalence (limMap T.hom) := by
  refine ⟨⟨_, 𝟙 _, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance),
    isInjectivelyFibrant_whiskerRight_of_sharedGenerators _ hF G hTest hLift hP⟩, ?_⟩
  change WeakEquivalence (limMap (𝟙 (P ⋙ changeBaseLift.{w, v} F)))
  infer_instance

end EnrichedModel

end HigherToposTheory
