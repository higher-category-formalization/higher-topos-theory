module

import HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison

open CategoryTheory HigherToposTheory StrictSimplicialDiagrams

example : List Lean.Name :=
  [``gradedHomEquiv_naturality, ``diagramHomIso_hom_app, ``uncurry_restrictionSmall_app,
    ``projectiveModel, ``projectiveBifibrantRestriction, ``uncurry_restrictionSmall_adjunct,
    ``localized_uncurry_restrictionSmall, ``exists_bifibrantDiagramSimplex_at_stage,
    ``exists_bifibrantObjectNerve_map_at_stage,
    ``simplicialMap_fullyFaithful_essSurj_iff_bergnerHom_bijective]

-- Restriction accepts a small shape, a larger object type and an independent ordinary hom universe.
noncomputable example {A : Type 2} [Category.{1} A] [EnrichedOrdinaryCategory SSet.{0} A]
    (C : SmallSimplicialCategory.{0}) {S : SSet.{0}} (u : coherentRealization.obj S ⟶ C)
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{0} C A)) (Q : ObjectProperty A)
    (h : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X)) :
    enrichedNerve P.FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{2, 0}.obj S) (enrichedNerve Q.FullSubcategory) :=
  restriction C P Q h u
