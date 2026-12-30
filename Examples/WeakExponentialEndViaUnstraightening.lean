module

import HigherToposTheory.Chapter4.WeakExponentialLimit.EndViaUnstraightening
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The original diagrams move through the lifted chain `0 ⟶ 1 ⟶ 2`.
The slice family retains the two separate base labels and its value on
each identity and on the moving indexing arrow.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

noncomputable section

private abbrev A := ULift.{2,0} (Fin 2)
private abbrev B := ULift.{2,0} (Fin 3)
private abbrev K := nerve Aᵒᵖ
private abbrev C := nerve B

private def label (x : Aᵒᵖ × A) : B :=
  ULift.up ⟨x.1.unop.down.rev.val + x.2.down.val, by
    have := x.1.unop.down.rev.isLt
    have := x.2.down.isLt
    omega⟩

private def labelFunctor : Aᵒᵖ × A ⥤ B where
  obj := label
  map {x y} f := by
    have h₁ : y.1.unop ≤ x.1.unop := leOfHom f.1.unop
    have h₂ : x.2 ≤ y.2 := leOfHom f.2
    exact homOfLE (show (label x).down ≤ (label y).down from
      Nat.add_le_add (Fin.rev_le_rev.2 h₁) h₂)

private def productNerve : (K ⊗ nerve A) ⟶ nerve (Aᵒᵖ × A) where
  app _ := ↾fun x ↦ x.1.prod' x.2
  naturality _ _ _ := rfl

private def cylinder : K ⊗ (Δ[1] : SSet.{2}) ⟶ C :=
  (K ◁ (stdSimplex.isoNerve.{2} 1).hom) ≫ productNerve ≫ nerveMap labelFunctor

private def endpoint (j : Fin 2) : K ⟶ C :=
  lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ cylinder

set_option backward.isDefEq.respectTransparency false in
private theorem cylinder_at (j : Fin 2) (d : (Δ[0] : SSet.{2}) ⟶ Δ[1])
    (h : d = SSet.const (stdSimplex.obj₀Equiv.symm j)) :
    d ≫ curry cylinder = functionSpaceDiagramPoint (endpoint j) := by
  have hi : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{2}) ⟶ Δ[0]) = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have ht := uncurry_functionSpaceDiagramPoint (endpoint j) (Δ[0] : SSet.{2})
  rw [hi, Category.id_comp] at ht
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, ht, endpoint, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [h, whiskerLeft_snd, comp_lift, lift_snd, SSet.comp_const, SSet.comp_const]

private def transformation : ((ihom K).obj C).Edge
    (diagramVertex (endpoint 0)) (diagramVertex (endpoint 1)) where
  edge := SSet.yonedaEquiv (curry cylinder)
  src_eq := by
    change ((ihom K).obj C).δ 1 (SSet.yonedaEquiv (curry cylinder)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, cylinder_at 0 _ stdSimplex.δ_one_eq_const,
      Equiv.apply_symm_apply]
  tgt_eq := by
    change ((ihom K).obj C).δ 0 (SSet.yonedaEquiv (curry cylinder)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, cylinder_at 1 _ stdSimplex.δ_zero_eq_const,
      Equiv.apply_symm_apply]

private def rightPoint : (Δ[0] : SSet.{2}) ⟶ RightTransformations (endpoint 0) (endpoint 1) :=
  SSet.yonedaEquiv.symm ((rightMappingSpaceVertexEquiv _ _).symm transformation)

private def endPoint : (Δ[0] : SSet.{2}) ⟶ comparisonEnd (endpoint 0) (endpoint 1) :=
  rightPoint ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1)

private def inputVertex (i : Fin 2) : K _⦋0⦌ :=
  nerveEquiv.symm (op (ULift.up i.rev))

private def movingArrow : K _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := op (ULift.up (1 : Fin 2))) (X₁ := op (ULift.up (0 : Fin 2)))
    (homOfLE (show (ULift.up (0 : Fin 2) : A) ≤ ULift.up 1 by decide)).op

private def expected (i j : Fin 3) (h : i ≤ j) : C _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := ULift.up i) (X₁ := ULift.up j) (homOfLE h)

private def sliceFamily :=
  endFamilyEquiv (endpoint 0) (endpoint 1) (Δ[0] : SSet.{2}) endPoint

private def edgeInSlice (b : K _⦋1⦌) : C _⦋1⦌ :=
  (sliceFamily.val ≫ pullback.fst (twistedArrowProjection C)
    (endBaseMap (endpoint 0) (endpoint 1))).app (op ⦋0⦌)
      (b, stdSimplex.obj₀Equiv.symm 0)

set_option backward.isDefEq.respectTransparency false in
private theorem endPoint_edge (b : K _⦋1⦌) :
    edgeInSlice b = cylinder.app (op ⦋1⦌) (b, ArrowHomotopyComparison.intervalEdge.edge) := by
  have h : edgeInSlice b = MappingEnd.edgeAt endPoint b :=
    endFamilyEquiv_edgeAt (endpoint 0) (endpoint 1) endPoint b
  rw [h, endPoint, rightTransformationsToEnd_edgeAt, rightPoint, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]
  change ((ihom.ev K).app C).app (op ⦋1⦌) (b, SSet.yonedaEquiv (curry cylinder)) = _
  rw [← uncurry_curry cylinder]
  rfl

example : edgeInSlice movingArrow = expected 0 2 (by decide) := by
  rw [endPoint_edge]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

example : edgeInSlice (Edge.id (inputVertex 0)).edge = expected 0 1 (by decide) := by
  rw [endPoint_edge]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

example :
    edgeInSlice (Edge.id (inputVertex 1)).edge = expected 1 2 (by decide) := by
  rw [endPoint_edge]
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro i
  fin_cases i <;> rfl

-- Retain the actual base on the full cylinder parameter.
example (f : (Δ[1] : SSet.{2}) ⟶ RightTransformations (endpoint 0) (endpoint 1)) :
    (endFamilyEquiv (endpoint 0) (endpoint 1) Δ[1]
      (f ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))).val ≫
      (endTargetFibration (endpoint 0) (endpoint 1)).hom =
      fst (twistedArrow K) Δ[1] ≫ twistedArrowProjection K :=
  (endFamilyEquiv (endpoint 0) (endpoint 1) _ _).property

-- Restrict the same parameterized family at the second endpoint of the cylinder.
example (f : (Δ[1] : SSet.{2}) ⟶ RightTransformations (endpoint 0) (endpoint 1)) :
    endFamilyEquiv (endpoint 0) (endpoint 1) Δ[0]
      ((stdSimplex.δ 0 ≫ f) ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1)) =
      (endFamilyEquiv (endpoint 0) (endpoint 1) Δ[1]
        (f ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))).reparameterize
          (stdSimplex.δ 0) := by
  rw [Category.assoc, endFamilyEquiv_comp_parameter]

example :
    (endSliceMappingIso (endpoint 1) (endpoint 1)).hom.app (op ⦋0⦌)
      (SSet.yonedaEquiv (endIdentityInFiber (endpoint 1))) =
      sliceZeroHomEquiv _ _ (endIdentitySliceMap (endpoint 1)) :=
  endIdentityInFiber_to_slice (endpoint 1)

-- The underlying chain of the moving twisted simplex is `1 → 1 → 1 → 0`.
private def movingTwistedSimplex : (twistedArrow K) _⦋1⦌ :=
  K.σ (0 : Fin 3) (K.σ (0 : Fin 2) movingArrow)

example :
    (((endIdentitySliceMap (endpoint 1)).left ≫ pullback.fst (twistedArrowProjection C)
      (endBaseMap (endpoint 1) (endpoint 1))).app (op ⦋1⦌) movingTwistedSimplex).obj 0 =
      ULift.up (1 : Fin 3) := by
  rw [endIdentitySliceMap_fst_app]
  rfl

example :
    (((endIdentitySliceMap (endpoint 1)).left ≫ pullback.fst (twistedArrowProjection C)
      (endBaseMap (endpoint 1) (endpoint 1))).app (op ⦋1⦌) movingTwistedSimplex).obj 3 =
      ULift.up (2 : Fin 3) := by
  rw [endIdentitySliceMap_fst_app]
  rfl
