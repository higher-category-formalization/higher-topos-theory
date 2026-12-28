module

import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter4.IdempotentCoherence

/-! Restrict the actual localization tetrahedron along an original strict
marked refinement and keep the commuting endpoint squares of its prisms. -/

open CategoryTheory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero HypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

private abbrev I := largeComparisonIndex J X

private abbrev liftedKan := simplicialEnrichmentULift.{u + 1, u + 2} KanCat.{u + 1}

private abbrev nativeNerveChart :=
  (simplicialNerveEnrichmentULiftIso.{u + 1, u + 2} KanCat.{u + 1}).inv

private abbrev originalRefinementMap {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (Δ[1] : SSet.{u + 2}) ⟶ I (J := J) (X := X) :=
  SSet.yonedaEquiv.symm (edgeULiftUp.{u + 2} (literalRefinementEdge r)).edge

/-- The exact product of the displayed tetrahedron with a strict original
refinement of hypercovers. -/
private def localizationRefinementPrism
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (I (J := J) (X := X)) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) :
    (Δ[1] : SSet.{u + 2}) ⊗ Δ[3] ⟶ spaces.{u + 1} :=
  (originalRefinementMap r ▷ Δ[3]) ≫
    functorSimplicialSetSimplexEquiv (I (J := J) (X := X)) spaces.{u + 1} ⦋3⦌
      (SSet.yonedaEquiv T)

/-- Taking a face of the refinement prism is exactly evaluation of the
specified diagram face on the literal refinement. -/
private theorem localizationRefinementPrism_face
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (I (J := J) (X := X)) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) :
    ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ i) ≫ localizationRefinementPrism T r =
      (originalRefinementMap r ▷ Δ[2]) ≫
        functorSimplicialSetSimplexEquiv (I (J := J) (X := X)) spaces.{u + 1} ⦋2⦌
          (SSet.yonedaEquiv (stdSimplex.δ i ≫ T)) := by
  have h := functorSimplicialSetSimplexEquiv_naturality (I (J := J) (X := X)) spaces.{u + 1}
    (SimplexCategory.δ i) (SSet.yonedaEquiv T)
  change functorSimplicialSetSimplexEquiv (I (J := J) (X := X)) spaces.{u + 1} ⦋2⦌
    ((functorSimplicialSet (I (J := J) (X := X)) spaces.{u + 1}).δ i
      (SSet.yonedaEquiv T)) = _ at h
  rw [← stdSimplex.yonedaEquiv_δ_comp] at h
  rw [localizationRefinementPrism, whisker_exchange_assoc]
  exact congrArg (fun f => (originalRefinementMap r ▷ Δ[2]) ≫ f) h.symm

/-- Every tetrahedron in a face prism of the actual localization tetrahedron
gives the coherence equation in the native Kan enrichment. -/
private theorem localizationRefinementPrism_commutes
    (T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (I (J := J) (X := X)) spaces.{u + 1})
    {a b : Index (ObjectClass.split J X)} (r : a ⟶ b) (i : Fin 4) (k : Fin 3) :
    CoherentNerveTetrahedronCommutes (D := liftedKan.{u}) ((boundary 3).ι ≫ prismSimplex k ≫
      (β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ i) ≫ localizationRefinementPrism T r ≫
        nativeNerveChart.{u}) := by
  simpa only [Category.assoc] using coherentNerveTrianglePrism_tetrahedron_commutes
    (D := liftedKan.{u})
    ((β_ (Δ[2] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom ≫
      ((Δ[1] : SSet.{u + 2}) ◁ stdSimplex.δ i) ≫ localizationRefinementPrism T r ≫
        nativeNerveChart.{u}) k
    (fun A B => (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom A B))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
