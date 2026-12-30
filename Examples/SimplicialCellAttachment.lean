module

import HigherToposTheory.Chapter4.SimplicialWeightedCells
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
In the self-enrichment of simplicial sets, the weight of the identity of the
tensor unit against an identity contains the whole target simplicial set as
a retract. In particular this includes the simplicial interval and its edge.
-/

open CategoryTheory CategoryTheory.Category MonoidalCategory
open HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.SimplicialArrowFactorization
open scoped MonoidalClosed

noncomputable section

attribute [-instance] CategoryTheory.Enriched.Functor.instEnrichedCategoryFunctorType

private abbrev unitGen : (𝟙_ SSet.{0}) ⟶ (𝟙_ SSet.{0}) := 𝟙 _

set_option maxHeartbeats 600000 in
example (X : SSet.{0}) : ∃ (e : X ⟶ squareWeight unitGen (arrowDiagram (𝟙 X)))
    (r : squareWeight unitGen (arrowDiagram (𝟙 X)) ⟶ X), e ≫ r = 𝟙 X := by
  let p : X ⟶ ((ihom (𝟙_ SSet.{0})).obj X) := MonoidalClosed.unitNatIso.hom.app X
  let q : ((ihom (𝟙_ SSet.{0})).obj X) ⟶ X := MonoidalClosed.unitNatIso.inv.app X
  have w : p ≫ eHomWhiskerLeft SSet.{0} _ (originalArrow (arrowDiagram (𝟙 X))) =
      p ≫ eHomWhiskerRight SSet.{0} (originalArrow (arrowDiagram unitGen)) _ := by
    rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
    change p ≫ eHomWhiskerLeft SSet.{0} (𝟙_ SSet.{0}) (𝟙 X) =
      p ≫ eHomWhiskerRight SSet.{0} unitGen X
    rw [eHomWhiskerLeft_id, eHomWhiskerRight_id]
  let fromArrow := arrowDiagram unitGen
  let toArrow := arrowDiagram (𝟙 X)
  let e : X ⟶ squareWeight unitGen toArrow := squareLift (f := fromArrow) (g := toArrow) p p w
  refine ⟨e, diagramEnrichedHomProjection fromArrow.toEnrichedFunctor toArrow.toEnrichedFunctor
      .source ≫ q, ?_⟩
  have h := squareLift_source_assoc (f := fromArrow) (g := toArrow) p p w q
  exact h.trans (MonoidalClosed.unitNatIso.hom_inv_id_app X)
