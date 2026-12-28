module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMarkedSphereReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierMarkedLegReadback

/-! The marked coefficient edge has the literal refinement of the
anchor simplex, including the casts to the based-map endpoints. -/

open CategoryTheory Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open LocalModelStructure HypercoverIndex VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev MarkedCoefficient
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (K : KanCat.{u}) := originalVerdierCoefficient M hMw dM K

theorem originalMarkedCoefficientEdge_simplex
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
    (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
    (K : KanCat.{u}) {b : Index (ObjectClass.split J X)}
    (v : b.obj.left ⟶ (MarkedCoefficient M hMw dM K).F)
    (p : (BaseMap X (MarkedCoefficient M hMw dM K).G) _⦋0⦌)
    (e : Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ (MarkedCoefficient M hMw dM K).η))
      (joinedPrismRestriction b p)) (j : JoinedPrismMark b) :
    (originalMarkedCoefficientEdge M hMw dM K v p e j).edge =
      (e.map (simplicialPresheafMappingPrecomp (MarkedCoefficient M hMw dM K).G (mark j).hom.left)).edge := by
  dsimp only [originalMarkedCoefficientEdge, originalVerdierMarkedEdge]
  rfl

end

end HigherToposTheory.HoyoisEquivalenceRecognition
