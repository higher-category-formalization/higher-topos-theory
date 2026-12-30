module

import HigherToposTheory.Chapter3.EnrichedModel.GeneratedEnrichedCofibrations

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedModel

universe w v u u'

attribute [local instance] enrichedCategory

/-- The image of the empty-to-point inclusion fails the generated right lifting test
because its new object has no preimage. -/
example {S : Type u} {T : Type u'} [Category.{w} S] [Category.{max w v} T]
    [MonoidalCategory S] [MonoidalCategory T] [ModelCategory S] [ModelCategory T]
    [IsLocallyPresentable.{w} S] [HasInitial S] [HasInitial T]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
    [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
    [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorLeft X)]
    [∀ X : T, PreservesColimit (Functor.empty.{0} T) (tensorRight X)]
    [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
    [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
    (F : S ⥤ T) [F.Monoidal] [PreservesColimitsOfSize.{w, w} F]
    {I : Type w} {A B : I → S} (i : ∀ k, A k ⟶ B k)
    (hI : weakSaturation.{w} (ofHoms i) = cofibrations S)
    (hT : (ofHoms (fun k ↦ F.map (i k))).rlp = trivialFibrations T)
    (hF : cofibrations S ≤ (cofibrations T).inverseImage F)
    (H : MorphismProperty (EnrichedCat.{w, u, w} S))
    (hH : weakSaturation.{w} H = enrichedCofibrations S) :
    ¬ (SharedSmallCore.imageGenerators (changeBaseLift.{w, v} F) H).rlp
      ((changeBaseLift.{w, v} F).map (addObject S)) := by
  rw [SharedSmallCore.imageGenerators_rlp_eq_enrichedCells_rlp F i hI hT hF H hH,
    enrichedCells_rlp_iff]
  rintro ⟨hs, _⟩
  obtain ⟨x, _⟩ := hs (ULift.up PUnit.unit)
  exact PEmpty.elim x.down
