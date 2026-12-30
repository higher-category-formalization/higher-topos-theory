module

import HigherToposTheory.Chapter5.RelativePointwiseUnit
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import all Examples.WeakExponentialCofinalUnit
import all Examples.WeakExponentialExponentMate

/-!
# Extending the moving identity labels on the four-element chain

Restrict the actual readback to the one-skeleton and extend again. The
relative construction fixes the entire restriction, including the square
over `0 ⟶ 3`, and retains the original triangles on both ends.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev j := (C.skeleton 2).ι

private theorem movingExtension :
    ∃ (η : AdjunctionUnitTransformation L R) (G : C ⟶ C.op)
      (ε : AdjunctionUnitTransformation G R),
      ε.IsUnit ∧ IsQuasicategoryLeftAdjoint G R ∧ j ≫ G = j ≫ L ∧
      j ▷ Δ[1] ≫ ε.h = j ▷ Δ[1] ≫ η.h ∧
      (ε.component (point 0)).edge ≠ (Edge.id (point 0)).edge ∧
      (ε.component (point 0)).edge ≠ (ε.component (point 3)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 0) (ε.component (point 0)).edge ∧
      chosen.SymmetricUnitTriangles (point 1) interchange (point 3) (ε.component (point 3)).edge := by
  obtain ⟨_, η, hu, hm, hd, h₀, h₃⟩ := movingReadback
  let H : SSet.Homotopy j ((j ≫ L) ≫ R) := {
    h := j ▷ Δ[1] ≫ η.h
    h₀ := by rw [SSet.ι₀_comp_assoc, η.h₀, Category.comp_id]; rfl
    h₁ := by rw [SSet.ι₁_comp_assoc, η.h₁, ← Category.assoc j]; rfl
    rel := ((Subcomplex.isInitialBot (X := (C.skeleton 2 : SSet.{0}))).isInitialObj
      (tensorRight (Δ[1] : SSet.{0}))).hom_ext _ _ }
  have hj : Function.Surjective (j.app (op ⦋0⦌)) :=
    fun x ↦ ⟨⟨x, C.mem_skeleton x⟩, rfl⟩
  have comp (a : (C.skeleton 2 : SSet.{0}) _⦋0⦌) :
      intervalEdge a ≫ j ▷ Δ[1] = intervalEdge (j.app (op ⦋0⦌) a) := by
    rw [intervalEdge, lift_whiskerRight, SSet.const_comp]
  obtain ⟨G, ε, ha, he, hg, hr⟩ := exists_relative_pointwiseUnit R j (j ≫ L) H hj
    (fun a ↦ ⟨η.component _, by
      change _ = intervalEdge a ≫ j ▷ Δ[1] ≫ η.h
      rw [← Category.assoc (intervalEdge a), comp, η.component_yoneda], η.isPointwiseUnit_component hu _⟩)
  change j ▷ Δ[1] ≫ ε.h = j ▷ Δ[1] ≫ η.h at hr
  have eq (x : C _⦋0⦌) : (ε.component x).edge = (η.component x).edge := by
    obtain ⟨a, rfl⟩ := hj x
    apply SSet.yonedaEquiv.symm.injective
    rw [ε.component_yoneda, η.component_yoneda, ← comp, Category.assoc (intervalEdge a), hr, Category.assoc (intervalEdge a)]
  exact ⟨η, G, ε, he, ha, hg, hr, by rwa [eq], by rwa [eq, eq], by rwa [eq], by rwa [eq]⟩

end

end WeakExponentialExponentMateExamples
