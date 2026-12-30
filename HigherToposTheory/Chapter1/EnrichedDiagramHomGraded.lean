module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects

/-!
# The universal graded transformation of the enriched Hom of diagrams

The projections of the enriched Hom object of two diagrams form a graded
natural transformation, used with the Hom objects of HTT Proposition A.3.3.6.
-/

public section

open CategoryTheory Category MonoidalCategory MonoidalClosed Limits

namespace HigherToposTheory.EnrichedFunctorCategory

universe u v c a

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V] {C : Type c} [EnrichedCategory V C]
  {A : Type a} [EnrichedCategory V A]
  [HasLimitsOfShape (Discrete C) V] [HasLimitsOfShape (Discrete (C × C)) V]
  [HasEqualizers V]

/-- The graded natural transformation given by the projections of the enriched Hom. -/
@[expose] noncomputable def diagramHomGraded (P Q : EnrichedFunctor V C A) :
    GradedNatTrans ((Center.ofBraided V).obj (diagramEnrichedHom P Q)) P Q where
  app := diagramEnrichedHomProjection P Q
  naturality x y := by
    have h := (diagramEnrichedHomEquiv P Q _ (𝟙 _)).naturality x y
    simpa only [diagramEnrichedHomEquiv_app, Category.id_comp] using h

end HigherToposTheory.EnrichedFunctorCategory
