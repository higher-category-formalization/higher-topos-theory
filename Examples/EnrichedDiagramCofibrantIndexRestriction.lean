module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.RestrictionQuillenEquivalence
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy
import HigherToposTheory.Chapter1.EnrichedDiagramModels

/-!
# Literal restriction to a cofibrant enriched index

The replacement is taken in a model on the supplied enriched categories, for an
excellent base. The projective diagram models may have been chosen separately
from the ones in the proof of A.3.3.8. Their weak equivalences suffice to
identify the induced functor.

Ported from Book PR #1343 (box A), adapted to `main`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel

universe w u a h

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] [ModelCategory (Enr (V := V))]

example (D : Enr (V := V)) (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (h : IsExcellentModelCategory V) (hT : T.IsModelCompatible)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A) :
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    let B := EnrichedFunctorCategory V C A
    let E := EnrichedFunctorCategory V D A
    weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V →
    ∀ [ModelCategory B] [ModelCategory E]
      (wc : weakEquivalences B = EnrichedFunctorCategory.diagramWeakEquivalences)
      (wd : weakEquivalences E = EnrichedFunctorCategory.diagramWeakEquivalences),
      ∃ F : (weakEquivalences E).Localization ≌ (weakEquivalences B).Localization,
        F.functor = modelLocalizedRestriction p wc wd ∧
        Nonempty ((weakEquivalences E).Q ⋙ F.functor ≅
          restriction A p ⋙ (weakEquivalences B).Q) := by
  intro C p B E hw _ _ wc wd
  have hp : enrichedWeakEquivalences V p := hw ▸ mem_weakEquivalences p
  have he := RestrictionEquivalence.restrictionLocalization_isEquivalence T S h hT I J hI hJ p hp
  let : (modelLocalizedRestriction p wc wd).IsEquivalence :=
    (modelLocalizedRestriction_isEquivalence_iff p wc wd).2 he
  exact ⟨(modelLocalizedRestriction p wc wd).asEquivalence, rfl,
    ⟨modelLocalizedRestrictionComparison p wc wd⟩⟩
