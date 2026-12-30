module

public import HigherToposTheory.Chapter6.RelativeHomotopyBoundary
public import HigherToposTheory.Chapter6.SliceConnectivity
public import HigherToposTheory.Chapter6.PresentableDiagramOvercategories
public import HigherToposTheory.Chapter5.TruncationReflection

import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter6.SliceConnectivity

/-!
# Relative homotopy objects in the original slices

The terms of [HTT Remark 6.5.1.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=678)
use the last-vertex sphere evaluation of Definition 6.5.1.1. The reflection
unit belongs to the literal point slice of the quasicategory in which that
sphere is formed.
-/

public section

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u w v

namespace HigherToposTheory.RelativeHomotopyBoundary

/-- The actual evaluation edge, followed by its original 0-truncation unit. -/
structure SphereTruncation {C : SSet.{v}} (x : C _⦋0⦌) (n : ℕ) where
  cone : simplicialJoin (Δ[0] : SSet.{v}) (Equator n) ⟶ C
  cone_restrict : simplicialJoinInr _ _ ≫ cone = SSet.const x
  isLimit : IsLimitDiagram cone
  apex : C _⦋0⦌
  evaluation : Edge apex x
  evaluation_eq : SSet.yonedaEquiv.symm evaluation.edge = sphereEvaluationEdge n ≫ cone
  object : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)) _⦋0⦌
  unit : Edge (overcategoryVertex evaluation) object
  isLocalization : IsLocalizationMorphism (truncatedObjectProperty 0 _)
    (SSet.yonedaEquiv.symm unit.edge)

/-- The reflected vertex belongs to the original full subcategory of
discrete objects in its point slice. -/
theorem SphereTruncation.isDiscrete {C : SSet.{v}} [C.Quasicategory]
    {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x n) :
    IsTruncatedObject 0 τ.object := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact ((isLocalizationMorphism_iff_isIso_precompose_edge _ τ.unit).1 τ.isLocalization).1

/-- The original connectivity predicate uses the same cone, evaluation and
truncation unit. -/
theorem SphereTruncation.hasTrivialHomotopyGroup {C : SSet.{v}}
    {x : C _⦋0⦌} {n : ℕ} (τ : SphereTruncation x n)
    (h : IsTruncatedObject (-2) τ.object) : HasTrivialHomotopyGroup x n :=
  ⟨τ.cone, τ.cone_restrict, τ.isLimit, τ.apex, τ.evaluation, τ.evaluation_eq,
    τ.object, h, τ.unit, τ.isLocalization⟩

/-- Both hemisphere inclusions preserve the evaluation edge used by the
original connectivity predicates. -/
theorem sphereEvaluationEdge_upper (i : ℕ) :
    sphereEvaluationEdge.{v} i ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (equatorUpper i ≫ upperSphere i)) =
      sphereEvaluationEdge (i + 1) := by
  unfold sphereEvaluationEdge
  erw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, equatorLastVertex_sphere]

theorem sphereEvaluationEdge_lower (i : ℕ) :
    sphereEvaluationEdge.{v} i ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ (equatorLower i ≫ lowerSphere i)) =
      sphereEvaluationEdge (i + 1) := by
  unfold sphereEvaluationEdge
  erw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, equatorLastVertex_lowerSphere]

private theorem sphereEvaluationEdge_target (n : ℕ) :
    stdSimplex.δ (0 : Fin 2) ≫ sphereEvaluationEdge.{v} n =
      SSet.const (boundaryLastVertex n) ≫ simplicialJoinInr (Δ[0] : SSet.{v}) (Equator n) := by
  unfold sphereEvaluationEdge
  erw [← LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inr,
    Category.assoc, Iso.hom_inv_id_assoc,
    simplicialJoinInr_naturality]

private theorem small_standardPoint : FunctorToTypes.Small.{u} (Δ[0] : SSet.{v}) := by
  exact fun _ ↦ inferInstance

/-- Apply the canonical presentability theorem to the given point classifier. -/
theorem isPresentable_pointSlice {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u,w} C) (x : C _⦋0⦌) :
    IsIndPresentableQuasicategory.{u,w}
      (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) w}) ⟶ C)) := by
  let : FunctorToTypes.Small.{u} (Δ[0] : SSet.{max (u + 1) w}) := small_standardPoint
  let p : (Δ[0] : SSet.{max (u + 1) w}) ⟶ C := SSet.const x
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  exact (isPresentableQuasicategory_iff_isIndPresentableQuasicategory _).1
    (((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2
      hC).simplicialOvercategory_of_small p)

/-- Use the actual constant-sphere limit and the coherent reflection unit in
the original slice, with the same smallness bound as the ambient category. -/
theorem exists_sphereTruncation {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u,w} C) (x : C _⦋0⦌) (n : ℕ) :
    Nonempty (SphereTruncation x n) := by
  let : FunctorToTypes.Small.{u} (Equator.{max (u + 1) w} n) := by
    intro d
    change Small.{u} {a : (Δ[n + 1] : SSet.{max (u + 1) w}).obj d //
      a ∈ (∂Δ[n + 1]).obj d}
    infer_instance
  obtain ⟨cone, hq, hlim⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2
    hC).exists_limitDiagram (K := Equator n) (SSet.const x)
  let q : simplicialJoin (Δ[0] : SSet.{max (u + 1) w}) (Equator n) ⟶ C := cone
  change simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w}) (Equator n) ≫ q = SSet.const x at hq
  let e := sphereEvaluationEdge n ≫ q
  have he : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const x := by
    change _ ≫ (sphereEvaluationEdge n ≫ q) = _
    rw [← Category.assoc, sphereEvaluationEdge_target, Category.assoc, hq, SSet.comp_const]
  let ev : Edge (C.δ 1 (SSet.yonedaEquiv e)) x :=
    ⟨SSet.yonedaEquiv e, rfl, by
      change C.δ 0 (SSet.yonedaEquiv e) = x
      rw [← stdSimplex.yonedaEquiv_δ_comp, he, SSet.yonedaEquiv_const]⟩
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{max (u + 1) w}) ⟶ C)
  let : D.Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨L, hL⟩ := TruncationReflection.exists_truncationLocalizationMorphism
    (k := 0) (by decide) (isPresentable_pointSlice hC x) (overcategoryVertex ev)
  let unit : Edge (overcategoryVertex ev) (D.δ 0 (SSet.yonedaEquiv L)) :=
    ⟨SSet.yonedaEquiv L, by
      change D.δ 1 (SSet.yonedaEquiv L) = overcategoryVertex ev
      rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hL.1, rfl⟩
  refine ⟨⟨q, hq, hlim, _, ev, Equiv.symm_apply_apply _ _, _, unit, ?_⟩⟩
  change IsLocalizationMorphism _ (SSet.yonedaEquiv.symm (SSet.yonedaEquiv L))
  simpa only [Equiv.symm_apply_apply] using hL.2

/-- The inputs for the relative degree-`n` term lie in the original slice
over the codomain and then in its original slice over the given edge. -/
theorem exists_relativeSphereTruncation {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u,w} C) {x y : C _⦋0⦌} (f : Edge x y) (n : ℕ) :
    Nonempty (SphereTruncation (overcategoryVertex f) n) := by
  let : (simplicialOvercategory (SSet.const y : Δ[0] ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact exists_sphereTruncation (isPresentable_pointSlice hC y) (overcategoryVertex f) n

end HigherToposTheory.RelativeHomotopyBoundary
