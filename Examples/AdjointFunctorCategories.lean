module

import HigherToposTheory.Chapter5.AdjointFunctorCategories
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import Mathlib.CategoryTheory.SingleObj

/-! A nonidentity mate in the original functor quasicategory. Both functors are
the identity of the nerve of the one-object group of integers. The unit triangles
show that passing to the right mate keeps the actual central generator. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.AdjointFunctorCategories

private abbrev I := (Δ[1] : SSet.{u})

private def identityUnit (C : SSet.{u}) :
    AdjunctionUnitTransformation (𝟙 C) (𝟙 C) where
  h := fst C I
  h₀ := by simp
  h₁ := by simp
  rel := ((Subcomplex.isInitialBot (X := C)).isInitialObj
    (tensorRight I)).hom_ext _ _

private theorem identityUnit_component (C : SSet.{u}) (x : C _⦋0⦌) :
    (identityUnit C).component x = SSet.Edge.id x := by
  apply SSet.Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [AdjunctionUnitTransformation.component_yoneda]
  change IntervalCorrespondence.intervalEdge x ≫ fst C I = _
  rw [IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_fst]
  rw [SSet.Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
    SSet.yonedaEquiv_symm_zero, SSet.comp_const]

private theorem opIdentityEdge {C : SSet.{u}} (x : C _⦋0⦌) :
    opEdge (SSet.Edge.id x) = SSet.Edge.id (SSet.opObjEquiv (X := C).symm x) := by
  apply SSet.Edge.ext
  simp only [opEdge_edge, SSet.Edge.id_edge, SSet.op_σ, Equiv.apply_symm_apply,
    show (0 : Fin 1).rev = 0 from rfl]

private theorem identityUnit_isUnit (C : SSet.{u}) [C.Quasicategory] :
    (identityUnit C).IsUnit := by
  intro x y
  let : C.op.Quasicategory := HigherToposTheory.quasicategory_op
  rw [AdjunctionUnitTransformation.mappingSpaceComparison, identityUnit_component,
    opIdentityEdge]
  change IsIso (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap (𝟙 C.op) (opObjEquiv.symm y) (opObjEquiv.symm x) ≫
      rightMappingSpacePostcompose (opObjEquiv.symm y) (SSet.Edge.id (opObjEquiv.symm x))))
  rw [rightMappingSpaceMap_id, Category.id_comp]
  have h := rightMappingSpacePostcompose_id_in_homotopyCategory (X := C.op)
    (opObjEquiv.symm y) (opObjEquiv.symm x)
  exact h.symm ▸ inferInstance

private abbrev G := Multiplicative ℤ
private abbrev A := SingleObj G
private abbrev X := nerve A
private abbrev star : A := SingleObj.star G
private abbrev gen : G := Multiplicative.ofAdd 1

private def centralTransformation : 𝟭 A ⟶ 𝟭 A where
  app _ := gen
  naturality _ _ f := by
    simp only [Functor.id_map, SingleObj.comp_as_mul]
    exact mul_comm (gen : G) (show G from f)

private noncomputable def actualTransformation : SSet.Homotopy (𝟙 X) (𝟙 X) :=
  nerveNatTransHomotopy centralTransformation


open HigherToposTheory.AdjointFunctorCategories
  (existsRightMateWithPrescribedUnits exists_adjointFunctorEquivalence FunLeft FunRight)

private def atVertex (n : ℕ) : (Δ[n] : SSet) ⟶ X ⊗ Δ[n] :=
  lift (SSet.const (nerveEquiv.symm star)) (𝟙 _)

private def evaluatedEdge (f : X ⊗ I ⟶ X) : G :=
  (SSet.yonedaEquiv (atVertex 1 ≫ f) : ComposableArrows A 1).map' 0 1

private theorem evaluatedEdge_identity : evaluatedEdge (fst X I) = 1 := rfl

private theorem evaluatedEdge_original : evaluatedEdge actualTransformation.h = gen := rfl

private theorem evaluatesTriangle (U : X ⊗ (Δ[2] : SSet) ⟶ X) :
    evaluatedEdge (X ◁ stdSimplex.δ (0 : Fin 3) ≫ U) *
      evaluatedEdge (X ◁ stdSimplex.δ (2 : Fin 3) ≫ U) =
      evaluatedEdge (X ◁ stdSimplex.δ (1 : Fin 3) ≫ U) := by
  let z : ComposableArrows A 2 := SSet.yonedaEquiv (atVertex 2 ≫ U)
  have face (i : Fin 3) :
      evaluatedEdge (X ◁ stdSimplex.δ i ≫ U) = (X.map (SimplexCategory.δ i).op z).map' 0 1 := by
    have hi : atVertex 1 ≫ (X ◁ stdSimplex.δ i) = stdSimplex.δ i ≫ atVertex 2 := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [atVertex]
        exact (SSet.comp_const _ _).symm
      · simp [atVertex]
    unfold evaluatedEdge
    rw [← Category.assoc, hi, Category.assoc]
    have h : SSet.yonedaEquiv (stdSimplex.δ i ≫ (atVertex 2 ≫ U)) =
        X.map (SimplexCategory.δ i).op z :=
      (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) (atVertex 2 ≫ U)).symm
    exact congrArg (fun f : ComposableArrows A 1 ↦ (f.map' 0 1 : G)) h
  rw [face, face, face]
  change (show G from z.map' 1 2) * (show G from z.map' 0 1) =
    (show G from z.map' 0 2)
  exact (z.map'_comp 0 1 2).symm

/-- A central generator of the one-object integer group gives a nonidentity
left transformation. The actual mate has the same generator as its
component, as witnessed by the shared long edge of the two unit triangles. -/
example :
    ∃ (β : SSet.Homotopy (𝟙 X) (𝟙 X)) (γ : AdjunctionUnitTransformation (𝟙 X) (𝟙 X))
      (U V : X ⊗ (Δ[2] : SSet) ⟶ X),
      X ◁ stdSimplex.δ (0 : Fin 3) ≫ U = actualTransformation.h ∧
      X ◁ stdSimplex.δ (0 : Fin 3) ≫ V = β.h ∧
      X ◁ stdSimplex.δ (1 : Fin 3) ≫ U = γ.h ∧
      X ◁ stdSimplex.δ (1 : Fin 3) ≫ V = γ.h ∧
      evaluatedEdge actualTransformation.h = gen ∧ evaluatedEdge β.h = gen ∧ β.h ≠ fst X I := by
  obtain ⟨β, γ, U, V, hU₂, hU₀, hU₁, hV₂, hV₀, hV₁⟩ :=
    existsRightMateWithPrescribedUnits actualTransformation (identityUnit X)
      (identityUnit X) (identityUnit_isUnit X)
  have hU := evaluatesTriangle U
  have hV := evaluatesTriangle V
  rw [hU₀, hU₂, hU₁, Category.comp_id, evaluatedEdge_original] at hU
  rw [hV₀, hV₂, hV₁, id_whiskerRight, Category.id_comp] at hV
  change gen * evaluatedEdge (fst X I) = _ at hU
  change evaluatedEdge β.h * evaluatedEdge (fst X I) = _ at hV
  rw [evaluatedEdge_identity, mul_one] at hU hV
  refine ⟨β, γ, U, V, ?_, ?_, hU₁, hV₁, evaluatedEdge_original, hV.trans hU.symm, ?_⟩
  · simpa only [Category.comp_id] using hU₀
  · simpa only [id_whiskerRight, Category.id_comp] using hV₀
  · intro h
    rw [h, evaluatedEdge_identity] at hV
    exact (by decide : gen ≠ (1 : G)) (hU.trans hV.symm)

example : ∃ F : (FunLeft X X : SSet) ⟶ (FunRight X X : SSet).op,
    SSet.categoricalEquivalences F :=
  exists_adjointFunctorEquivalence X X

end HigherToposTheory.Examples.AdjointFunctorCategories
