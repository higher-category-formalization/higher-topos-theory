module

import HigherToposTheory.Chapter1.EnrichedDiagramQuillenReduction
import Mathlib.AlgebraicTopology.ModelCategory.CofibrantObjectHomotopy

/-!
# Literal restriction to a cofibrant enriched index

The replacement is taken in a model on the supplied enriched categories. The
projective diagram models may have been chosen separately from the ones in
A.3.3.8. Their weak equivalences suffice to identify the induced functor.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  HomotopicalAlgebra MorphismProperty
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel

universe w u a h

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [ModelCategory V]
  [IsLocallyPresentable.{w} V] [(weakEquivalences V).IsStableUnderFilteredColimits.{w,w}]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorLeft X)]
  [∀ X : V, PreservesColimitsOfSize.{w,w} (tensorRight X)]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
  [IsLocallyPresentable.{w} A] [ModelCategory (Enr (V := V))]

example (D : Enr (V := V)) (T : EnrichedTensors V A) (S : EnrichedCotensors V A)
    (I J : MorphismProperty A) [IsSmall.{w} I] [IsSmall.{w} J]
    (hI : I.rlp = trivialFibrations A) (hJ : J.rlp = fibrations A)
    {K : Type w} {U W : K → V} (i : ∀ k, U k ⟶ W k)
    (Jv : MorphismProperty V) [IsSmall.{w} Jv]
    (hgen : weakSaturation.{w} (ofHoms i) = cofibrations V) (hJv : Jv.rlp = fibrations V)
    (hV : ∀ X : V, IsCofibrant X) (hT : T.IsModelCompatible)
    (hpush : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom → Cofibration (P □ Q).hom)
    (hleft : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence P.hom → WeakEquivalence (P □ Q).hom)
    (hright : ∀ P Q : Arrow V, Cofibration P.hom → Cofibration Q.hom →
      WeakEquivalence Q.hom → WeakEquivalence (P □ Q).hom)
    (monoCof : ∀ ⦃X Y : V⦄ (f : X ⟶ Y) [Mono f], cofibrations V f)
    (prodCof : ∀ ⦃X Y X' Y' : V⦄ (f : X ⟶ Y) (g : X' ⟶ Y'),
      cofibrations V f → cofibrations V g → cofibrations V (prod.map f g)) :
    letI := weakEquivalences_isMonoidal_of_pushoutProduct hV hleft hright
    let C := CofibrantObject.HoCat.resolutionObj D
    let p := CofibrantObject.HoCat.pResolutionObj D
    let B := EnrichedFunctorCategory V C A
    let E := EnrichedFunctorCategory V D A
    weakEquivalences (Enr (V := V)) = enrichedWeakEquivalences V →
    ∀ [ModelCategory B] [ModelCategory E]
      (wc : weakEquivalences B = diagramWeakEquivalences)
      (wd : weakEquivalences E = diagramWeakEquivalences),
      ∃ F : (weakEquivalences E).Localization ≌ (weakEquivalences B).Localization,
        F.functor = modelLocalizedRestriction p wc wd ∧
        Nonempty ((weakEquivalences E).Q ⋙ F.functor ≅
          restriction A p ⋙ (weakEquivalences B).Q) := by
  let := weakEquivalences_isMonoidal_of_pushoutProduct hV hleft hright
  intro C p B E hw _ _ wc wd
  have hp : enrichedWeakEquivalences V p := hw ▸ mem_weakEquivalences p
  have he := (enrichedDiagramRestrictionQuillenEquivalences T S I J i Jv
    hV hT hI hJ hgen hJv hpush hleft hright monoCof prodCof p hp).1
  let : (modelLocalizedRestriction p wc wd).IsEquivalence :=
    (modelLocalizedRestriction_isEquivalence_iff p wc wd).2 he
  exact ⟨(modelLocalizedRestriction p wc wd).asEquivalence, rfl,
    ⟨modelLocalizedRestrictionComparison p wc wd⟩⟩
