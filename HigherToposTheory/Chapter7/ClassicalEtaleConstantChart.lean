module

public import HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter7.BoundedHypercoverKanTestNaturality
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafChartUnit
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction

/-! The coefficient chart unit on the whole constant Kan test diagram. -/

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open LocalModelStructure StrictSimplicialDiagrams RestrictionEquivalence SliceClassification EnrichedFunctorCategory

universe u

noncomputable section

variable {C : Type u} [SmallCategory C] {X : C} (hX : IsTerminal X)

attribute [local instance] kanQuillenModelCategory

private abbrev M := presheafProjectiveModel C

private theorem projectiveBifibrant_objectwiseKan :
    letI := (M (C := C)).model
    bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u}) ≤ objectwiseKan C := by
  let := (M (C := C)).model
  intro A hA j
  exact ⟨trivial, ProjectiveModel.bifibrant_evaluation (presheafIndex C)
    simplicialEnrichedTensors.{u} simplicialEnrichedCotensors.{u} (M (C := C)) A hA.2.1 hA.2.2 j⟩

private def projectivePointwiseKanNerve :=
  letI := (M (C := C)).model
  fullInclusionNerve (projectiveBifibrant_objectwiseKan (C := C))

private def pointwiseConstantTest :=
  projectiveKanTestNerve hX ≫ projectivePointwiseKanNerve (C := C)

private theorem projectivePointwiseKanNerve_comp :
    projectivePointwiseKanNerve (C := C) ≫ HypercoverFiniteRefinement.pointwiseKanChart C =
      projectivePresheafComparison C (M (C := C)) := by
  let := (M (C := C)).model
  have h := restriction_fullInclusion (presheafIndex C)
    (P := bifibrantDiagrams (presheafIndex C) (⊤ : ObjectProperty SSet.{u}))
    (Q := bifibrantObjects (⊤ : ObjectProperty SSet.{u}))
    (fun F j ↦ projectiveBifibrant_objectwiseKan F.obj F.property j)
    (projectiveBifibrant_objectwiseKan (C := C)) (le_refl _) (fun F j ↦ F.property j)
    (coherentRealizationOrdinaryAugmentation Cᵒᵖ)
  rw [fullInclusionNerve_refl, CategoryTheory.Functor.map_id] at h
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (projectivePresheafTargetIso C).hom) (h.trans (Category.comp_id _)))

private theorem pointwiseConstantTest_comp :
    pointwiseConstantTest hX ≫ HypercoverFiniteRefinement.pointwiseKanChart C = testPresheaf C := by
  rw [pointwiseConstantTest, Category.assoc, projectivePointwiseKanNerve_comp,
    projectiveKanTestNerve_comp]

public def completedConstantTest :
    spaces.{u} ⟶ presheaves (nerve C) :=
  pointwiseConstantTest hX ≫ completedKanNerveInclusion C ≫ completedStrictPresheafChart C

/-- The completed presheaf chart and the native constant test functor are related by
one coherent unit. Its restriction works for every coefficient arrow. -/
public def completedConstantTestUnit : SSet.Homotopy (testPresheaf C) (completedConstantTest hX) :=
  let H := homotopyPrecomp (pointwiseConstantTest hX) (pointwiseKanChartUnit C)
  simplicialHomotopyOfCylinder H.h (H.h₀.trans (pointwiseConstantTest_comp hX)) H.h₁

public theorem completedConstantTestUnit_isIso (k : spaces.{u} _⦋0⦌) :
    IsIso (homMk (homEdge (completedConstantTestUnit hX) k)) := by
  let H := homotopyPrecomp (pointwiseConstantTest hX) (pointwiseKanChartUnit C)
  have h : IsIso (homMk (homEdge H k)) := by
    rw [homEdge_homotopyPrecomp]
    exact pointwiseKanChartUnit_isIso C _
  apply isIso_homMk_of_edge_eq _ _ _ h
  apply SSet.yonedaEquiv.symm.injective
  simp only [homEdge_yoneda]
  rfl

end

end HigherToposTheory.HoyoisTestSpaceNaturality
