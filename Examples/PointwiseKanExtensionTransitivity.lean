module

import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter4.RelativeColimits
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.PrefixPointJoinHorn

/-!
The vertex `0` and the edge `0 → 1` in `Δ²` are nested proper full
subcategories. For the coherent-cylinder projection, the pointwise
conditions compare the two cones at vertex `2`. The smaller comma
object contains the actual edge `0 → 2`, whose projected endpoints
are distinct in the interval base.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial
open LeanFormalizations.Quasicategories
  (prefixPointJoinStdIso prefixPointJoinStdIso_base prefixPointJoinStdIso_point)

namespace HigherToposTheory.PointwiseKanExtension.Examples

noncomputable section

private abbrev Triangle := (Δ[2] : SSet.{2})
private abbrev Interval := (Δ[1] : SSet.{2})
private abbrev Point := (Δ[0] : SSet.{2})
private abbrev Total := Interval ⊗ SSet.coherentIso
private abbrev projection : Total ⟶ Interval := CartesianMonoidalCategory.fst _ _

private def onlyFirst : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 0

private def firstTwo : ObjectProperty Triangle.HomotopyCategory :=
  fun x ↦ (stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x)).val < 2

private theorem onlyFirst_le_firstTwo : onlyFirst ≤ firstTwo := by
  intro x h
  change stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x) = 0 at h
  change (stdSimplex.obj₀Equiv (SSet.HomotopyCategory.objEquiv x)).val < 2
  rw [h]
  decide

private abbrev C₀ := (fullSubcategory Triangle onlyFirst : SSet.{2})
private abbrev C₁ := (fullSubcategory Triangle firstTwo : SSet.{2})
private abbrev i₀ := (fullSubcategory Triangle onlyFirst).ι
private abbrev i₁ := (fullSubcategory Triangle firstTwo).ι
private abbrev nested := onlyFirst.inverseImage (SSet.mapHomotopyCategory i₁)
private abbrev j := (fullSubcategory C₁ nested).ι

private def point (n : Fin 3) : Point ⟶ Triangle :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ n)

private abbrev first := SSet.yonedaEquiv (point 0)
private abbrev middle := SSet.yonedaEquiv (point 1)
private abbrev last := SSet.yonedaEquiv (point 2)

example :
    middle ∈ (fullSubcategory Triangle firstTwo).obj (op ⦋0⦌) ∧
    middle ∉ (fullSubcategory Triangle onlyFirst).obj (op ⦋0⦌) ∧
    last ∉ (fullSubcategory Triangle firstTwo).obj (op ⦋0⦌) := by
  simp only [mem_fullSubcategory_obj_zero, firstTwo, onlyFirst]
  change (1 : ℕ) < 2 ∧ (1 : Fin 3) ≠ 0 ∧ ¬ (2 : ℕ) < 2
  decide

private abbrev base : Triangle ⟶ Interval := SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2))

private def diagram : Triangle ⟶ Total :=
  CartesianMonoidalCategory.lift base (SSet.const SSet.coherentIso.x₀)

private theorem diagram_projection : diagram ≫ projection = base := CartesianMonoidalCategory.lift_fst _ _

private theorem projection_lifts : (monomorphisms SSet.{2}).rlp projection :=
  SSet.coherentIso.rlp_cylinder_fst Interval

private theorem projection_categoricalFibration : SSet.categoricalFibrations projection :=
  fun _ _ i hi ↦ projection_lifts i hi.1

private theorem projection_colimit {K : SSet.{2}} (c : simplicialJoin K Point ⟶ Total) :
    IsRelativeColimitDiagram projection c := by
  have hp : trivialKanFibrations projection := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact projection_lifts
  apply (isRelativeColimitDiagram_iff_rlp _ _).2
  exact (HigherToposTheory.isRelativeColimitDiagram_iff_shared _ _).1
    (isRelativeColimitDiagram_of_trivialKanFibrations hp c)

private theorem middleExtension :
    IsPointwiseRelativeLeftKanExtension nested (j ≫ i₁ ≫ diagram) projection
      (i₁ ≫ base) (i₁ ≫ diagram) :=
  ⟨(Category.assoc _ _ _).symm, by rw [Category.assoc, diagram_projection], fun _ ↦ projection_colimit _⟩

private def joinToInterval : simplicialJoin Point Point ⟶ Interval :=
  (prefixPointJoinStdIso 0).hom

private theorem joinToInterval_inl :
    simplicialJoinInl Point Point ≫ joinToInterval = firstVertex 1 :=
  prefixPointJoinStdIso_point 0

private theorem joinToInterval_inr :
    simplicialJoinInr Point Point ≫ joinToInterval = stdSimplex.δ (0 : Fin 2) :=
  prefixPointJoinStdIso_base 0

private def coneMap : Point ⟶ commaLink onlyFirst last := by
  let f : simplicialJoin Point Point ⟶ Triangle := joinToInterval ≫ stdSimplex.δ (1 : Fin 3)
  have hf : simplicialJoinInr Point Point ≫ f = SSet.yonedaEquiv.symm last := by
    change simplicialJoinInr Point Point ≫ joinToInterval ≫
      stdSimplex.δ (1 : Fin 3) = SSet.yonedaEquiv.symm last
    rw [← Category.assoc, joinToInterval_inr, Equiv.symm_apply_apply]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    rw [← SSet.stdSimplex.map_comp]
    exact congrArg (SSet.stdSimplex.{2}.map) (SimplexCategory.Hom.ext_zero_left _ _ (by decide))
  let w := (simplicialOvercategoryHomEquiv (SSet.yonedaEquiv.symm last) Point).symm ⟨f, hf⟩
  let v : C₀ _⦋0⦌ := ⟨first, (mem_fullSubcategory_obj_zero onlyFirst _).2 rfl⟩
  refine pullback.lift w (SSet.const v) ?_
  rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, SSet.const_comp]
  change simplicialJoinInl Point Point ≫ joinToInterval ≫
    stdSimplex.δ (1 : Fin 3) = SSet.const first
  rw [← Category.assoc, joinToInterval_inl, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
    stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) =
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
  rw [← SSet.stdSimplex.map_comp]
  rfl

private theorem coneMap_evaluation :
    simplicialJoinBifunctor.map (coneMap ×ₘ 𝟙 Point) ≫ inducedCommaCone onlyFirst diagram last =
      joinToInterval ≫ stdSimplex.δ (1 : Fin 3) ≫ diagram := by
  rw [inducedCommaCone, ← Category.assoc, linkEvaluation_on_probe]
  simp only [coneMap, pullback.lift_fst, Equiv.apply_symm_apply, Category.assoc]

example :
    IsRelativeColimitDiagram projection (inducedCommaCone onlyFirst diagram last) ∧
    IsRelativeColimitDiagram projection (inducedCommaCone firstTwo diagram last) ∧
    simplicialJoinInl Point Point ≫ simplicialJoinBifunctor.map (coneMap ×ₘ 𝟙 Point) ≫
      inducedCommaCone onlyFirst diagram last ≫ projection = stdSimplex.δ (1 : Fin 2) ∧
    simplicialJoinInr Point Point ≫ simplicialJoinBifunctor.map (coneMap ×ₘ 𝟙 Point) ≫
      inducedCommaCone onlyFirst diagram last ≫ projection = stdSimplex.δ (0 : Fin 2) := by
  let : InnerFibration projection :=
    ((SSet.categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges projection).1
      projection_categoricalFibration).1
  let : Total.Quasicategory := SSet.quasicategory_of_innerFibration projection
  have h := isPointwiseRelativeLeftKanExtension_iff_of_middleExtension onlyFirst_le_firstTwo
    diagram projection base middleExtension
  have large : IsPointwiseRelativeLeftKanExtension firstTwo (i₁ ≫ diagram) projection base diagram :=
    ⟨rfl, diagram_projection, fun _ ↦ projection_colimit _⟩
  have small := h.1 large
  have he : simplicialJoinBifunctor.map (coneMap ×ₘ 𝟙 Point) ≫
      inducedCommaCone onlyFirst diagram last ≫ projection =
      joinToInterval ≫ stdSimplex.δ (1 : Fin 3) ≫ base := by
    rw [← Category.assoc, coneMap_evaluation]
    simp only [Category.assoc, diagram_projection]
  refine ⟨small.pointwise last, (h.2 small).pointwise last, ?_, ?_⟩
  · rw [he, ← Category.assoc, joinToInterval_inl]
    change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      stdSimplex.map (SimplexCategory.δ (1 : Fin 2))
    rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    exact congrArg (SSet.stdSimplex.{2}.map) (SimplexCategory.Hom.ext_zero_left _ _ (by decide))
  · rw [he, ← Category.assoc, joinToInterval_inr]
    change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫
      stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
      stdSimplex.map (SimplexCategory.δ (0 : Fin 2))
    rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp]
    rfl

end

end HigherToposTheory.PointwiseKanExtension.Examples
