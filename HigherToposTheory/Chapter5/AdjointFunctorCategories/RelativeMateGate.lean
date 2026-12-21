module

import all HigherToposTheory.Chapter5.AdjointFunctorCategories.MateTriangles
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})

/-- The transposed mate triangle, with both units given as literal maps.
The mixed unit need only have the stated source and target. -/
def LeftMateTriangle {C D : SSet.{u}} [C.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g₀ : D ⟶ C}
    (η₀ : AdjunctionUnitTransformation f₀ g₀)
    (γ : AdjunctionUnitTransformation f₁ g₀) : Prop :=
  ∃ (α : Homotopy f₀ f₁) (U : C ⊗ (Δ[2] : SSet.{u}) ⟶ C),
    C ◁ stdSimplex.δ (2 : Fin 3) ≫ U = η₀.h ∧
    C ◁ stdSimplex.δ (0 : Fin 3) ≫ U = α.h ≫ g₀ ∧
    C ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h

/-- For a prescribed right transformation the triangle using the second
unit is available. The only additional triangle input here is
`LeftMateTriangle` for the resulting mixed unit. -/
theorem rightEdgeTriangles_of_leftMateTriangle {C D : SSet.{u}} [C.Quasicategory]
    {f₀ f₁ : C ⟶ D} {g₀ g₁ : D ⟶ C}
    (β : Homotopy g₁ g₀) (η₀ : AdjunctionUnitTransformation f₀ g₀)
    (η₁ : AdjunctionUnitTransformation f₁ g₁)
    (h : ∀ γ : AdjunctionUnitTransformation f₁ g₀, LeftMateTriangle η₀ γ) :
    ∃ (α : Homotopy f₀ f₁) (γ : AdjunctionUnitTransformation f₁ g₀)
      (U V : C ⊗ (Δ[2] : SSet.{u}) ⟶ C),
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ U = η₀.h ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ U = α.h ≫ g₀ ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h ∧
      C ◁ stdSimplex.δ (2 : Fin 3) ≫ V = η₁.h ∧
      C ◁ stdSimplex.δ (0 : Fin 3) ≫ V = (f₁ ▷ I) ≫ β.h ∧
      C ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h := by
  obtain ⟨V, hV₂, hV₀⟩ := composeTriangle η₁.h ((f₁ ▷ I) ≫ β.h)
    ((show IntervalCorrespondence.intervalFace C 1 ≫ η₁.h = f₁ ≫ g₁ from η₁.h₁).trans
      (whiskered_homotopy₀ β f₁).symm)
  let γ : AdjunctionUnitTransformation f₁ g₀ :=
    { h := (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ V
      h₀ := by
        change IntervalCorrespondence.intervalFace C 0 ≫ _ = _
        rw [← Category.assoc, longFace₀, Category.assoc, hV₂]
        exact η₁.h₀
      h₁ := by
        change IntervalCorrespondence.intervalFace C 1 ≫ _ = _
        rw [← Category.assoc, longFace₁, Category.assoc, hV₀]
        exact whiskered_homotopy₁ β f₁
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, hbad⟩, _⟩
        exact False.elim hbad }
  obtain ⟨α, U, hU₂, hU₀, hU₁⟩ := h γ
  exact ⟨α, γ, U, V, hU₂, hU₀, hU₁, hV₂, hV₀, rfl⟩

/-- The mapping-cylinder comparison can be replaced by a cofibration whose
restriction into any quasicategory has relative lifts against every
simplicial monomorphism. The other leg has the same lifting property. -/
theorem relativeCylinderComparison {C D : SSet.{u}} {f : C ⟶ D}
    (M : IntervalCorrespondence C D) (hp : IsCocartesianFibration M.projection)
    (F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion))
    (hF : ∀ x, HigherToposTheory.IsCocartesianEdge M.projection
      (IntervalCorrespondence.intervalEdge x ≫ F.hom)) :
    ∃ (W : SSet.{u}) (i : LeftExtensionCylinder f ⟶ W) (p : W ⟶ M.total),
      (monomorphisms SSet.{u}).rlp p ∧
      (∀ (Q : SSet.{u}) [Q.Quasicategory], (monomorphisms SSet.{u}).rlp ((pre i).app Q)) ∧
      LeftExtensionCylinder.prismIn f ≫ i ≫ p = F.hom ∧
      LeftExtensionCylinder.targetIn f ≫ i ≫ p = M.targetInclusion := by
  obtain ⟨j, hj, _, hjF, hjE⟩ := M.exists_categoricalCylinderComparison hp F hF
  let A := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp j
  have hi : categoricalEquivalences A.i := categoricalEquivalences.of_postcomp A.i A.p
    (categoricalEquivalence_of_rlp_monomorphisms A.hp) (A.fac.symm ▸ hj)
  refine ⟨A.Z, A.i, A.p, A.hp, fun Q _ ↦
    (show categoricalAnodyneExtensions A.i from ⟨A.hi, hi⟩).rlp_pre, ?_, ?_⟩
  · rwa [A.fac]
  · rwa [A.fac]

end

end HigherToposTheory.AdjointFunctorCategories
