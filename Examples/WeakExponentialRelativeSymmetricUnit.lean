module

import HigherToposTheory.Chapter4.WeakExponentialLimit.RelativeSymmetricUnit
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all Examples.WeakExponentialCofinalUnit
import all Examples.WeakExponentialExponentMate

/-!
# Relative lift for minimum on the four-element chain

The strict image test applies to the entire section. On each simplex the
relative problem now has a stationary solution: thinness forces every
prescribed boundary homotopy to agree with it. Check the actual cylinder
faces and the two distinct labels on the resulting global unit.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.Straightening
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private theorem movingNormalized (q : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R)) :
    CutNormalized (mappingEndDiagram q) := by
  obtain ⟨s, hz, he, rfl⟩ := pointLift q
  rw [mappingEndDiagram_point, ← cutCompatible_iff_cutNormalized,
    ← existsUnique_comparisonPreimage_iff_cutCompatible hz he]
  obtain ⟨v⟩ := transformation_point
  refine ⟨SSet.yonedaEquiv.symm v, ?_, fun p hp ↦ ?_⟩
  · apply LeanFormalizations.Quasicategories.sectionSpace_hom_ext
    have := mono_twistedArrowProjection_nerve A
    apply (cancel_mono (twistedArrowProjection C)).1
    exact (sectionSpaceHomEquiv _ _ _ _).property.trans (sectionSpaceHomEquiv _ _ _ _).property.symm
  · exact transformations_ext _ _

private theorem movingRelative {B K : SSet.{0}} {s : twistedArrow K ⟶ twistedArrow C}
    (hs : CutNormalized s) (i : B ⟶ K) : ExtendsCutNormalizations i s := by
  intro H hH
  refine ⟨fst _ _ ≫ s, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [ι₁_fst_assoc]
  · rw [Category.assoc]
  · rw [ι₀_fst_assoc]
    exact hs
  · have := mono_twistedArrowProjection_nerve A
    apply (cancel_mono (twistedArrowProjection C)).1
    rw [hH.2.1]
    rfl

open SimplicialPresheaf.ParameterizedTransformation

private theorem movingRelativeLift :
    ∃ (d : EndStraightening (𝟙 C) (L ≫ R))
      (s : Δ[0] ⟶ comparisonEnd (𝟙 C) (L ≫ R))
      (b : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf Δ[0])
      (B : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf
        (RightTransformations (𝟙 C) (L ≫ R)))
      (p : Δ[0] ⟶ RightTransformations (𝟙 C) (L ≫ R))
      (h : d.source.val.presheaf.ParameterizedTransformation d.target.val.presheaf (Δ[0] ⊗ Δ[1])),
      let η := unitOfRightTransformation p
      h.reparameterize SSet.ι₀ = B.reparameterize p ∧ h.reparameterize SSet.ι₁ = b ∧
      IsQuasicategoryLeftAdjoint L R ∧ η.IsUnit ∧
      (∀ a, chosen.SymmetricUnitTriangles (point 1) interchange a (η.component a).edge) ∧
      (∀ a, (η.component a).edge = MappingEnd.edgeAt s (Edge.id a).edge) ∧
      MappingEnd.edgeAt s (Edge.id (point 0)).edge ≠
        MappingEnd.edgeAt s (Edge.id (point 3)).edge ∧
      (η.component (point 0)).edge ≠ (Edge.id (point 0)).edge := by
  obtain ⟨d⟩ := exists_endStraightening (𝟙 C) (L ≫ R)
  obtain ⟨s, b, B, _, _, hbs, _, solve⟩ :=
    chosen.exists_symmetricUnit_relative_problem (point 1) interchange d
  obtain ⟨p, h, h₀, h₁, hl, hu, ht, ha⟩ := solve s hbs fun _ i ↦
    movingRelative ((movingNormalized _).restrict i) _
  refine ⟨d, s, b, B, p, h, h₀, h₁, hl, hu, ht, ha, ?_, unitAtZero_moves _⟩
  rw [← ha, ← ha]
  intro eq
  have hsrc := ((unitOfRightTransformation p).component (point 0)).src_eq
  rw [eq, ((unitOfRightTransformation p).component (point 3)).src_eq] at hsrc
  exact (by decide : (3 : A) ≠ 0) (nerveEquiv.symm.injective hsrc)

end

end WeakExponentialExponentMateExamples
