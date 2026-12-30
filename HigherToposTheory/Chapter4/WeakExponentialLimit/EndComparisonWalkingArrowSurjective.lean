module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonMap
public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare

/-!
# Walking-arrow surjectivity for the end comparison

For the walking arrow, square normalization gives an actual transformation.
The all-degree evaluation formula identifies its image under the canonical
comparison with the normalized section. This proves the point-surjectivity
up to homotopy part of [GHN, Proposition 5.1](https://arxiv.org/pdf/1501.02161#page=16)
for this index, without requiring fibrancy of the target. On vertices we also
identify the strict image as the sections fixed by square normalization.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

variable {C : SSet.{u}} {Z E : (Δ[1] : SSet.{u}) ⟶ C}

/-- The family underlying a compared point is exactly the twisted evaluation
of the square obtained by uncurrying the original edge of diagrams. -/
theorem rightTransformationsToEnd_walkingArrow_family
    (t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E) :
    (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0]
      (t ≫ rightTransformationsToEnd Z E)).val =
      fst _ _ ≫ walkingArrowEvaluation (uncurry (SSet.yonedaEquiv.symm
        (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro z
  rw [rightTransformationsToEnd_point_app]
  symm
  refine (evaluationApp (uncurry (SSet.yonedaEquiv.symm
    (rightMappingSpaceVertexEquiv _ _ (SSet.yonedaEquiv t)).edge)) d z.1 z.2).trans ?_
  rw [curry_uncurry, Equiv.apply_symm_apply]

/-- On points the walking-arrow comparison is strictly injective. This does
not assert injectivity on components. -/
theorem rightTransformationsToEnd_injective_stdSimplex_one (Z E : (Δ[1] : SSet.{u}) ⟶ C) :
    Function.Injective (fun t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E ↦
      t ≫ rightTransformationsToEnd Z E) := by
  intro t t' h
  let B := twistedArrow (Δ[1] : SSet.{u})
  let j := lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B)
  have e := congrArg (fun x : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E ↦
    j ≫ (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0] x).val) h
  simp only [rightTransformationsToEnd_walkingArrow_family, j, B, lift_fst_assoc, Category.id_comp] at e
  apply SSet.yonedaEquiv.injective
  apply (rightMappingSpaceVertexEquiv _ _).injective
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  simpa only [walkingArrowSquare_evaluation] using congrArg walkingArrowSquare e

/-- A literal section is strictly hit exactly when its two tetrahedra are
already normalized. General sections only need to be hit up to homotopy. -/
theorem exists_rightTransformationsToEnd_eq_mappingEndPoint_iff
    (a : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C)
    (hZ : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (hE : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    (∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      t ≫ rightTransformationsToEnd Z E = mappingEndPoint a hZ hE) ↔
      walkingArrowEvaluation (walkingArrowSquare a) = a := by
  constructor
  · rintro ⟨t, ht⟩
    have e := rightTransformationsToEnd_walkingArrow_family t
    rw [ht, mappingEndPoint, Equiv.apply_symm_apply] at e
    let B := twistedArrow (Δ[1] : SSet.{u})
    have h := congrArg (lift (𝟙 B) (stdSimplex.isTerminalObj₀.from B) ≫ ·) e
    simp only [B, lift_fst_assoc, Category.id_comp] at h
    rw [h, walkingArrowSquare_evaluation]
  · intro h
    obtain ⟨t, ht⟩ := exists_transformation (walkingArrowSquare a)
      (walkingArrowSquare_source a hZ) (walkingArrowSquare_target a hE)
    refine ⟨t, ?_⟩
    apply (sectionSpaceHomEquiv (twistedArrowProjection C) _ Δ[0]).injective
    apply Subtype.ext
    rw [rightTransformationsToEnd_walkingArrow_family, ht, Equiv.symm_apply_apply,
      uncurry_curry, h, mappingEndPoint, Equiv.apply_symm_apply]

/-- Every point of the walking-arrow end is homotopic to the image of a
right transformation, over the original two diagrams. -/
theorem rightTransformationsToEnd_surjective_stdSimplex_one
    (s : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) s) := by
  obtain ⟨q, _, _, hz, he, H⟩ := exists_walkingArrowSquare s
  obtain ⟨t, ht⟩ := (exists_rightTransformationsToEnd_eq_mappingEndPoint_iff
    (walkingArrowEvaluation q) hz he).2 (by rw [walkingArrowSquare_evaluation])
  exact ⟨t, ht.symm ▸ H⟩

end HigherToposTheory.WeakExponentialLimit
