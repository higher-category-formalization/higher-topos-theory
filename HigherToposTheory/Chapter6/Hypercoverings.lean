module

public import HigherToposTheory.Chapter3.CartesianExponentials
public import HigherToposTheory.Chapter5.AdjunctionUnit
public import HigherToposTheory.Chapter6.EffectiveEpimorphisms
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.ProductDiagramLegs
public import HigherToposTheory.Chapter6.SimplicialCoskeleton

import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.PresheafLimitsColimits
import HigherToposTheory.Chapter6.ConnectivityInvariance
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.PointwiseKanExtensionTransitivity
import all HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import all HigherToposTheory.Chapter6.SimplicialCoskeleton
import all HigherToposTheory.Chapter7.PointedGroupObjects

/-!
# Hypercoverings and effective hypercoverings in an ∞-topos

[HTT Definition 6.5.3.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693) and
[HTT Remark 6.5.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=693)
(April 9, 2017, printed pp. 675–676).
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Degrees, face maps, and homotopy-category naturality -/

/-- The coskeleton cutoff `n - 1` as an element of `WithBot ℕ`: `⊥` for `n = 0` and `(k : WithBot ℕ)`
for `n = k + 1`. -/
@[expose] def coskeletonPrevDegree (n : ℕ) : WithBot ℕ :=
  match n with
  | 0 => ⊥
  | k + 1 => (k : WithBot ℕ)

@[simp]
theorem coskeletonPrevDegree_zero : coskeletonPrevDegree 0 = ⊥ := rfl

@[simp]
theorem coskeletonPrevDegree_succ (k : ℕ) : coskeletonPrevDegree (k + 1) = (k : WithBot ℕ) := rfl

/-- The vertex of `(simplexCategoryNerve.{u}).op` corresponding to the ordinal `[n]`. -/
@[expose] def simplexVertex (n : ℕ) : (simplexCategoryNerve.{u}).op _⦋0⦌ :=
  SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌))

set_option backward.isDefEq.respectTransparency false in
/-- Every vertex of `(simplexCategoryNerve.{u}).op` is `simplexVertex n` for some `n : ℕ`. -/
theorem exists_eq_simplexVertex (x : (simplexCategoryNerve.{u}).op _⦋0⦌) :
    ∃ n : ℕ, x = simplexVertex.{u} n := by
  let a : SimplexCategory := AsSmall.down.obj ((SSet.opObjEquiv x).obj 0)
  refine ⟨a.len, ?_⟩
  apply SSet.opObjEquiv.injective
  unfold simplexVertex
  rw [Equiv.apply_symm_apply]
  apply ComposableArrows.ext₀
  rfl

/-- Evaluation of simplicial objects in `X` at degree `n`. -/
@[expose] def evalAtDegree (X : SSet.{u}) (n : ℕ) : simplicialObjectCategory X ⟶ X :=
  evalAtVertex (simplexVertex.{u} n) X

private theorem functionSpaceVertex_eq_curry {B X : SSet.{u}} (F : B ⟶ X) :
    functionSpaceVertexEquiv B X F = SSet.yonedaEquiv (curry (fst B Δ[0] ≫ F)) := by
  simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, curry',
    ← curry_natural_left, CartesianMonoidalCategory.rightUnitor_hom, whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the vertex of `simplicialObjectCategory X` corresponding to `U` at degree `n`
recovers `U_n`. -/
theorem evalAtDegree_app_functionSpaceVertexEquiv {X : SSet.{u}} (U : SimplicialObjectIn X)
    (n : ℕ) :
    (evalAtDegree X n).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) =
      SSet.yonedaEquiv (U.degree n) := by
  rw [SimplicialObjectIn.yonedaEquiv_degree]
  change (evalAtVertex (simplexVertex.{u} n) X).app (op ⦋0⦌)
    (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) =
    U.app (op ⦋0⦌) (simplexVertex.{u} n)
  have hc : SSet.yonedaEquiv (SSet.const (simplexVertex.{u} n) ≫ U) =
      U.app (op ⦋0⦌) (simplexVertex.{u} n) := by
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hc]
  have h1 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) ≫
      evalAtVertex (simplexVertex.{u} n) X) =
      (evalAtVertex (simplexVertex.{u} n) X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← h1, comp_evalAtVertex]
  have hu : uncurry (SSet.yonedaEquiv.symm
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) =
      fst (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ U := by
    rw [functionSpaceVertex_eq_curry, Equiv.symm_apply_apply, uncurry_curry]
  rw [hu, ← Category.assoc, CartesianMonoidalCategory.lift_fst]

set_option backward.isDefEq.respectTransparency false in
/-- The edge of `(simplexCategoryNerve.{u}).op` opposite to an ordinal map `φ : [m] ⟶ [n]`. -/
def simplexFaceEdge {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    Edge (simplexVertex.{u} n) (simplexVertex.{u} m) := by
  let e : (nerve (AsSmall.{u} SimplexCategory)ᵒᵖ) _⦋1⦌ :=
    ComposableArrows.mk₁ (AsSmall.up.map φ).op
  let f : (simplexCategoryNerve.{u}).op _⦋1⦌ :=
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋1⦌) e
  refine Edge.mk f ?_ ?_
  · have hnat := ConcreteCategory.congr_hom
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.naturality (SimplexCategory.δ (1 : Fin 2)).op) e
    change ((simplexCategoryNerve.{u}).op).δ 1 f = simplexVertex.{u} n
    rw [show ((simplexCategoryNerve.{u}).op).δ 1 f =
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
          ((nerve (AsSmall.{u} SimplexCategory)ᵒᵖ).δ 1 e) from hnat.symm]
    apply (SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory))).injective
    have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} n) =
        nerveVertex (AsSmall.up.obj ⦋n⦌) :=
      Equiv.apply_symm_apply _ _
    change SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) _ =
      SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} n)
    rw [hs]
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0
  · have hnat := ConcreteCategory.congr_hom
      ((nerveOpIso (AsSmall.{u} SimplexCategory)).hom.naturality (SimplexCategory.δ (0 : Fin 2)).op) e
    change ((simplexCategoryNerve.{u}).op).δ 0 f = simplexVertex.{u} m
    rw [show ((simplexCategoryNerve.{u}).op).δ 0 f =
        (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋0⦌)
          ((nerve (AsSmall.{u} SimplexCategory)ᵒᵖ).δ 0 e) from hnat.symm]
    apply (SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory))).injective
    have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} m) =
        nerveVertex (AsSmall.up.obj ⦋m⦌) :=
      Equiv.apply_symm_apply _ _
    change SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) _ =
      SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} m)
    rw [hs]
    apply ComposableArrows.ext₀
    exact nerveOpIso_hom_app_obj _ _ 0

/-- The morphism `U_n ⟶ U_m` induced by an ordinal map `φ : [m] ⟶ [n]`. -/
def SimplicialObjectIn.faceMap {X : SSet.{u}} (U : SimplicialObjectIn X) {m n : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    Edge (SSet.yonedaEquiv (U.degree n)) (SSet.yonedaEquiv (U.degree m)) :=
  ((simplexFaceEdge.{u} φ).map U).ofEq
    (SimplicialObjectIn.yonedaEquiv_degree U n).symm
    (SimplicialObjectIn.yonedaEquiv_degree U m).symm

/-- The underlying `1`-simplex of `U.faceMap φ` is the image of `(simplexFaceEdge φ).edge` under
`U`. -/
theorem SimplicialObjectIn.faceMap_edge {X : SSet.{u}} (U : SimplicialObjectIn X) {m n : ℕ}
    (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    (U.faceMap φ).edge = U.app (op ⦋1⦌) (simplexFaceEdge.{u} φ).edge := by rfl

/-- The face map `d₀ : U₁ ⟶ U₀` (opposite to `δ⁰ : [0] ⟶ [1]`, sending `0 ↦ 1`). -/
abbrev SimplicialObjectIn.face₀ {X : SSet.{u}} (U : SimplicialObjectIn X) :
    Edge (SSet.yonedaEquiv (U.degree 1)) (SSet.yonedaEquiv (U.degree 0)) :=
  U.faceMap (SimplexCategory.δ (0 : Fin 2))

/-- The face map `d₁ : U₁ ⟶ U₀` (opposite to `δ¹ : [0] ⟶ [1]`, sending `0 ↦ 0`). -/
abbrev SimplicialObjectIn.face₁ {X : SSet.{u}} (U : SimplicialObjectIn X) :
    Edge (SSet.yonedaEquiv (U.degree 1)) (SSet.yonedaEquiv (U.degree 0)) :=
  U.faceMap (SimplexCategory.δ (1 : Fin 2))

/-- The degree-`n` edge in `X` obtained by evaluating an edge `α` of `simplicialObjectCategory X`
at degree `n`, with endpoints rewritten as `U_n` and `V_n`. -/
def SimplicialObjectIn.edgeAtDegree {X : SSet.{u}} {U V : SimplicialObjectIn X}
    (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V)) (n : ℕ) :
    Edge (SSet.yonedaEquiv (U.degree n)) (SSet.yonedaEquiv (V.degree n)) :=
  (α.map (evalAtDegree X n)).ofEq
    (evalAtDegree_app_functionSpaceVertexEquiv U n)
    (evalAtDegree_app_functionSpaceVertexEquiv V n)

theorem isEffectiveEpimorphism_edgeAtDegree_iff {X : SSet.{u}} {U V : SimplicialObjectIn X}
    (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V)) (n : ℕ) :
    IsEffectiveEpimorphism (SimplicialObjectIn.edgeAtDegree α n) ↔
      IsEffectiveEpimorphism (α.map (evalAtDegree X n)) := by
  have h : ∀ {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b') (e : Edge a b),
      IsEffectiveEpimorphism (e.ofEq ha hb) ↔ IsEffectiveEpimorphism e := by
    intro a b a' b' ha hb e
    subst ha hb
    rfl
  exact h _ _ _

private def squareTri01 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i.val < 2 then 0 else 1, by
      intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i.val = 0 then 0 else 1, by
      intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide⟩))

private def squareTri10 : (Δ[2] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1] :=
  lift
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i.val = 0 then 0 else 1, by
      intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide⟩))
    (stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i : Fin 3 ↦ if i.val < 2 then 0 else 1, by
      intro a b hab; revert hab; fin_cases a <;> fin_cases b <;> decide⟩))

/-- Naturality of a morphism `α : U ⟶ V` of simplicial objects in the homotopy category `hX`:
for every ordinal map `φ : [m] ⟶ [n]`, the square with `α_n`, `α_m`, `U.faceMap φ`, and
`V.faceMap φ` commutes in `X.HomotopyCategory`. -/
theorem edgeAtDegree_naturality_homMk {X : SSet.{u}} [X.Quasicategory] {U V : SimplicialObjectIn X}
    (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V))
    {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) :
    homMk (SimplicialObjectIn.edgeAtDegree α n) ≫ homMk (V.faceMap φ) =
      homMk (U.faceMap φ) ≫ homMk (SimplicialObjectIn.edgeAtDegree α m) := by
  let S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge ▷ (Δ[1] : SSet.{u})) ≫
      uncurry (SSet.yonedaEquiv.symm α.edge)
  have hS_fst (i : Fin 2) : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫ S =
      SSet.yonedaEquiv.symm (α.map (evalAtVertex
        ((SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i)) X)).edge := by
    dsimp only [S]
    rw [← Category.assoc]
    have h1 : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u})) ≫
        (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge ▷ (Δ[1] : SSet.{u})) =
        lift (SSet.const ((SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm i))) (𝟙 (Δ[1] : SSet.{u})) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    rw [h1, ← comp_evalAtVertex, SSet.yonedaEquiv_symm_comp]
    rfl
  have hS_snd0 : SSet.ι₀ ≫ S = SSet.yonedaEquiv.symm ((simplexFaceEdge.{u} φ).map U).edge := by
    dsimp only [S]
    have hα0 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, α.src_eq]
    have hu0 : ((simplexCategoryNerve.{u}).op ◁ stdSimplex.δ (1 : Fin 2)) ≫
        uncurry (SSet.yonedaEquiv.symm α.edge) =
        fst (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ U := by
      rw [← uncurry_natural_left, hα0, functionSpaceVertex_eq_curry,
        Equiv.symm_apply_apply, uncurry_curry]
    have h2 : (SSet.ι₀ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫
        (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge ▷ (Δ[1] : SSet.{u})) =
        lift (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge)
          (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((simplexCategoryNerve.{u}).op ◁ stdSimplex.δ (1 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [← Category.assoc, h2, Category.assoc, hu0, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp]
    rfl
  have hS_snd1 : SSet.ι₁ ≫ S = SSet.yonedaEquiv.symm ((simplexFaceEdge.{u} φ).map V).edge := by
    dsimp only [S]
    have hα1 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm α.edge =
        SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V) := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, α.tgt_eq]
    have hu1 : ((simplexCategoryNerve.{u}).op ◁ stdSimplex.δ (0 : Fin 2)) ≫
        uncurry (SSet.yonedaEquiv.symm α.edge) =
        fst (simplexCategoryNerve.{u}).op (Δ[0] : SSet.{u}) ≫ V := by
      rw [← uncurry_natural_left, hα1, functionSpaceVertex_eq_curry,
        Equiv.symm_apply_apply, uncurry_curry]
    have h2 : (SSet.ι₁ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) ≫
        (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge ▷ (Δ[1] : SSet.{u})) =
        lift (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge)
          (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          ((simplexCategoryNerve.{u}).op ◁ stdSimplex.δ (0 : Fin 2)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [← Category.assoc, h2, Category.assoc, hu1, ← Category.assoc,
      CartesianMonoidalCategory.lift_fst, SSet.yonedaEquiv_symm_comp]
    rfl
  have hpt0 : (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = simplexVertex.{u} n := by
    have h := congrArg (SSet.yonedaEquiv (X := (simplexCategoryNerve.{u}).op) (n := ⦋0⦌))
      (SSet.const_comp (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
        (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge))
    rw [SSet.yonedaEquiv_const, ← stdSimplex.δ_one_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply] at h
    exact h.symm.trans (simplexFaceEdge.{u} φ).src_eq
  have hpt1 : (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) = simplexVertex.{u} m := by
    have h := congrArg (SSet.yonedaEquiv (X := (simplexCategoryNerve.{u}).op) (n := ⦋0⦌))
      (SSet.const_comp (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
        (SSet.yonedaEquiv.symm (simplexFaceEdge.{u} φ).edge))
    rw [SSet.yonedaEquiv_const, ← stdSimplex.δ_zero_eq_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply] at h
    exact h.symm.trans (simplexFaceEdge.{u} φ).tgt_eq
  have hm01_d2 : stdSimplex.δ (2 : Fin 3) ≫ squareTri01.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hm01_d0 : stdSimplex.δ (0 : Fin 3) ≫ squareTri01.{u} = SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hm10_d2 : stdSimplex.δ (2 : Fin 3) ≫ squareTri10.{u} = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hm10_d0 : stdSimplex.δ (0 : Fin 3) ≫ squareTri10.{u} =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  have hm_d1 : stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} =
      stdSimplex.δ (1 : Fin 3) ≫ squareTri10.{u} := by
    apply CartesianMonoidalCategory.hom_ext
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
  let diag : Edge (SSet.yonedaEquiv (U.degree n)) (SSet.yonedaEquiv (V.degree m)) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S))
      (by
        have hδ : X.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 2)).symm
        rw [hδ]
        have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} =
            stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        have hS : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S =
            (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u}) ≫ S := by
          simp only [Category.assoc]
        rw [hS, h, Category.assoc, hS_snd0,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ((simplexFaceEdge.{u} φ).map U).src_eq.trans
          (SimplicialObjectIn.yonedaEquiv_degree U n).symm)
      (by
        have hδ : X.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 2)).symm
        rw [hδ]
        have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} =
            stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
          · apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i; rfl
        have hS : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u} ≫ S =
            (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ squareTri01.{u}) ≫ S := by
          simp only [Category.assoc]
        rw [hS, h, Category.assoc, hS_snd1,
          stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact ((simplexFaceEdge.{u} φ).map V).tgt_eq.trans
          (SimplicialObjectIn.yonedaEquiv_degree V m).symm)
  have hComp1 : Edge.CompStruct (SimplicialObjectIn.edgeAtDegree α n) (V.faceMap φ) diag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (squareTri01.{u} ≫ S))
      (by
        have hδ : X.δ (2 : Fin 3) (SSet.yonedaEquiv (squareTri01.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ squareTri01.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (2 : Fin 3)).symm
        refine hδ.trans ?_
        rw [← Category.assoc, hm01_d2, hS_fst 0, Equiv.apply_symm_apply, hpt0]
        rfl)
      (by
        have hδ : X.δ (0 : Fin 3) (SSet.yonedaEquiv (squareTri01.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ squareTri01.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 3)).symm
        refine hδ.trans ?_
        rw [← Category.assoc, hm01_d0, hS_snd1, Equiv.apply_symm_apply]
        rfl)
      (by
        exact (stdSimplex.yonedaEquiv_δ_comp (squareTri01.{u} ≫ S) (1 : Fin 3)).symm)
  have hComp2 : Edge.CompStruct (U.faceMap φ) (SimplicialObjectIn.edgeAtDegree α m) diag :=
    Edge.CompStruct.mk (SSet.yonedaEquiv (squareTri10.{u} ≫ S))
      (by
        have hδ : X.δ (2 : Fin 3) (SSet.yonedaEquiv (squareTri10.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ squareTri10.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (2 : Fin 3)).symm
        refine hδ.trans ?_
        rw [← Category.assoc, hm10_d2, hS_snd0, Equiv.apply_symm_apply]
        rfl)
      (by
        have hδ : X.δ (0 : Fin 3) (SSet.yonedaEquiv (squareTri10.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) ≫ squareTri10.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (0 : Fin 3)).symm
        refine hδ.trans ?_
        rw [← Category.assoc, hm10_d0, hS_fst 1, Equiv.apply_symm_apply, hpt1]
        rfl)
      (by
        have hδ : X.δ (1 : Fin 3) (SSet.yonedaEquiv (squareTri10.{u} ≫ S)) =
            SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ squareTri10.{u} ≫ S) :=
          (stdSimplex.yonedaEquiv_δ_comp _ (1 : Fin 3)).symm
        refine hδ.trans ?_
        rw [← Category.assoc, ← hm_d1, Category.assoc]
        rfl)
  exact (HomotopyCategory.homMk_comp_homMk hComp1).trans
    (HomotopyCategory.homMk_comp_homMk hComp2).symm

/-! ### Section 2: Mapping-space bijectivity and coskeleton units -/

private theorem bijective_mapHomotopyCategory_of_geometric_rightMappingSpace
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (F : A ⟶ B) (x y : A _⦋0⦌)
    (h1 : simplicialGeometricWeakEquivalences (rightMappingSpaceMap F x y)) :
    Function.Bijective
      ((mapHomotopyCategory F).map (X := HomotopyCategory.mk x) (Y := HomotopyCategory.mk y)) := by
  let Q := toSimplicialGeometricHomotopyCategory.{u}
  let H := SimplicialGeometricHomotopyCategory.{u}
  have iso {S T : SSet.{u}} {f : S ⟶ T} (hf : simplicialGeometricWeakEquivalences f) :
      IsIso (Q.map f) :=
    Localization.inverts Q simplicialGeometricWeakEquivalences f hf
  have : IsIso (Q.map (rightMappingSpaceMap F x y)) := iso h1
  have : IsIso (Q.map (coherentRightMappingProjection.app (rightMappingSpace x y))) :=
    iso (coherentRightMappingProjection_geometricWeakEquivalence _)
  have : IsIso (Q.map (coherentRightMappingProjection.app
      (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)))) :=
    iso (coherentRightMappingProjection_geometricWeakEquivalence _)
  have : IsIso (Q.map (rightMappingComparison x y)) :=
    iso (forall_simplicialGeometricWeakEquivalences_rightMappingComparison A x y)
  have : IsIso (Q.map (rightMappingComparison (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y))) :=
    iso (forall_simplicialGeometricWeakEquivalences_rightMappingComparison B _ _)
  have hMapIso : IsIso (homotopyHomMap F (x := x) (y := y) rfl rfl) := by
    have hq : Q.map (rightMappingRealization.map (rightMappingSpaceMap F x y)) ≫
        Q.map (coherentRightMappingProjection.app
          (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y))) =
        Q.map (coherentRightMappingProjection.app (rightMappingSpace x y)) ≫
          Q.map (rightMappingSpaceMap F x y) := by
      rw [← Q.map_comp, ← Q.map_comp]
      exact congrArg Q.map (coherentRightMappingProjection.naturality (rightMappingSpaceMap F x y))
    have : IsIso (Q.map (rightMappingRealization.map (rightMappingSpaceMap F x y))) := by
      refine (isIso_comp_right_iff _ (Q.map (coherentRightMappingProjection.app
        (rightMappingSpace (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y))))).1 ?_
      rw [hq]
      infer_instance
    have hrc : Q.map (rightMappingRealization.map (rightMappingSpaceMap F x y)) ≫
        Q.map (rightMappingComparison (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)) =
        Q.map (rightMappingComparison x y) ≫ homotopyHomMap F (x := x) (y := y) rfl rfl := by
      rw [← Q.map_comp, rightMappingComparison_naturality, Q.map_comp]
      rfl
    refine (isIso_comp_left_iff (Q.map (rightMappingComparison x y)) _).1 ?_
    rw [← hrc]
    infer_instance
  let e1 := homEnrichedEquiv (C := A) x y
  let e2 := homEnrichedEquiv (C := B) (F.app (op ⦋0⦌) x) (F.app (op ⦋0⦌) y)
  let k := homotopyHomMap F (x := x) (y := y) rfl rfl
  refine ⟨fun φ ψ hp ↦ e1.injective ?_, fun χ ↦ ?_⟩
  · have h' := congrArg (fun a ↦ ForgetEnrichment.homTo H (e2 a)) hp
    have hEq := (homEnrichedEquiv_map F φ).trans (h'.trans (homEnrichedEquiv_map F ψ).symm)
    have h2 := congrArg (ForgetEnrichment.homOf H) ((cancel_mono k).1 hEq)
    exact (ForgetEnrichment.homOf_homTo H (e1 φ)).symm.trans
      (h2.trans (ForgetEnrichment.homOf_homTo H (e1 ψ)))
  · refine ⟨e1.symm (ForgetEnrichment.homOf H (ForgetEnrichment.homTo H (e2 χ) ≫ inv k)), ?_⟩
    apply e2.injective
    have h2 : ForgetEnrichment.homTo H (e2 ((mapHomotopyCategory F).map
        (e1.symm (ForgetEnrichment.homOf H (ForgetEnrichment.homTo H (e2 χ) ≫ inv k))))) =
        ForgetEnrichment.homTo H (e2 χ) := by
      rw [← homEnrichedEquiv_map F]
      change ForgetEnrichment.homTo H (e1 _) ≫ k = ForgetEnrichment.homTo H (e2 χ)
      rw [Equiv.apply_symm_apply, ForgetEnrichment.homTo_homOf, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    have h3 := congrArg (ForgetEnrichment.homOf H) h2
    exact (ForgetEnrichment.homOf_homTo H _).symm.trans
      (h3.trans (ForgetEnrichment.homOf_homTo H _))

/-- Restriction along a full subcategory inclusion induces a bijection on homotopy-category Homs
into any pointwise right Kan extension. -/
theorem bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan
    {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F G : B ⟶ C) (hG : IsPointwiseRightKan P G) :
    Function.Bijective
      ((mapHomotopyCategory ((pre (fullSubcategory B P).ι).app C)).map
        (X := HomotopyCategory.mk (functionSpaceVertexEquiv B C F))
        (Y := HomotopyCategory.mk (functionSpaceVertexEquiv B C G))) := by
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  let : ((ihom (fullSubcategory B P : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  exact bijective_mapHomotopyCategory_of_geometric_rightMappingSpace _ _ _
    (GroupoidResolution.geometric_rightMappingSpace_pre_of_pointwiseRightKan P F G hG)

/-- An edge `α : u ⟶ v` in `simplicialObjectCategory X` is a `k`-coskeleton unit morphism if its
target `v` is `k`-coskeletal (`IsPointwiseRightKan (diagramDegreeAtMost k)`) and its restriction
to `truncatedIndex k` is an equivalence. -/
@[expose] def IsCoskeletonUnit {X : SSet.{u}} (k : WithBot ℕ)
    {u v : (simplicialObjectCategory X) _⦋0⦌} (α : Edge u v) : Prop :=
  IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost k)
    ((functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).symm v) ∧
  IsIso (homMk (α.map (SimplicialCoskeleton.restriction k X)))

/-- Any two `k`-coskeleton units out of the same simplicial object differ by a unique isomorphism
between their targets in `h(simplicialObjectCategory X)`. -/
theorem IsCoskeletonUnit.exists_iso_comp {X : SSet.{u}} [X.Quasicategory] {k : WithBot ℕ}
    {u v v' : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u v} {β : Edge u v'}
    (hα : IsCoskeletonUnit k α) (hβ : IsCoskeletonUnit k β) :
    ∃ e : HomotopyCategory.mk v ≅ HomotopyCategory.mk v', homMk α ≫ e.hom = homMk β := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let P := SimplicialCoskeleton.diagramDegreeAtMost.{u} k
  let r := SimplicialCoskeleton.restriction k X
  let R := mapHomotopyCategory r
  have hbij (a b : (simplicialObjectCategory X) _⦋0⦌)
      (hb : IsPointwiseRightKan P ((functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).symm b)) :
      Function.Bijective (R.map (X := HomotopyCategory.mk a) (Y := HomotopyCategory.mk b)) := by
    obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective a
    obtain ⟨G, rfl⟩ := (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective b
    rw [Equiv.symm_apply_apply] at hb
    exact bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan P F G hb
  have : IsIso (R.map (homMk α)) := hα.2
  have : IsIso (R.map (homMk β)) := hβ.2
  obtain ⟨f, hf⟩ := (hbij v v' hβ.1).2 (inv (R.map (homMk α)) ≫ R.map (homMk β))
  obtain ⟨g, hg⟩ := (hbij v' v hα.1).2 (inv (R.map (homMk β)) ≫ R.map (homMk α))
  have hfg : f ≫ g = 𝟙 _ := (hbij v v hα.1).1 (by
    rw [R.map_comp, R.map_id, hf, hg, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id])
  have hgf : g ≫ f = 𝟙 _ := (hbij v' v' hβ.1).1 (by
    rw [R.map_comp, R.map_id, hg, hf, Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id])
  refine ⟨⟨f, g, hfg, hgf⟩, (hbij u v' hβ.1).1 ?_⟩
  rw [R.map_comp, hf, IsIso.hom_inv_id_assoc]

/-- Any two `k`-coskeleton units out of `u` have equivalent degree-`m` components in `Fun(Δ¹, X)`. -/
theorem IsCoskeletonUnit.areHomotopic_degree {X : SSet.{u}} [X.Quasicategory] {k : WithBot ℕ}
    {u v v' : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u v} {β : Edge u v'}
    (hα : IsCoskeletonUnit k α) (hβ : IsCoskeletonUnit k β) (m : ℕ) :
    AreHomotopic
      (SSet.yonedaEquiv.symm (α.map (evalAtDegree X m)).edge : (Δ[1] : SSet.{u}) ⟶ X)
      (SSet.yonedaEquiv.symm (β.map (evalAtDegree X m)).edge) := by
  obtain ⟨e, he⟩ := hα.exists_iso_comp hβ
  let F := mapHomotopyCategory (evalAtDegree X m)
  refine areHomotopic_of_commSq (Iso.refl _) (F.mapIso e) ?_
  rw [Iso.refl_hom, Category.id_comp]
  change F.map (homMk α) ≫ F.map e.hom = F.map (homMk β)
  rw [← F.map_comp, he]

/-- The effective-epimorphism property of the degree-`m` component of a `k`-coskeleton unit is
independent of the choice of coskeleton unit. -/
theorem IsCoskeletonUnit.isEffectiveEpimorphism_degree_iff {X : SSet.{u}} [X.Quasicategory]
    {k : WithBot ℕ} {u v v' : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u v} {β : Edge u v'}
    (hα : IsCoskeletonUnit k α) (hβ : IsCoskeletonUnit k β) (m : ℕ) :
    IsEffectiveEpimorphism (α.map (evalAtDegree X m)) ↔
      IsEffectiveEpimorphism (β.map (evalAtDegree X m)) :=
  isEffectiveEpimorphism_iff_of_areHomotopic (hα.areHomotopic_degree hβ m)

private theorem section_app_zero {A B : SSet.{u}} {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = 𝟙 A) (w : A _⦋0⦌) : g.app (op ⦋0⦌) (f.app (op ⦋0⦌) w) = w :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) w

set_option backward.isDefEq.respectTransparency false in
private theorem section_map_edge {A B : SSet.{u}} [A.Quasicategory] {f : A ⟶ B} {g : B ⟶ A}
    (h : f ≫ g = 𝟙 A) {a b : A _⦋0⦌} (φ : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
    (mapHomotopyCategory g).map ((mapHomotopyCategory f).map φ) ≫
        eqToHom (congrArg HomotopyCategory.mk (section_app_zero h b)) =
      eqToHom (congrArg HomotopyCategory.mk (section_app_zero h a)) ≫ φ := by
  have hEdge {x y : A _⦋0⦌} (e : Edge x y) :
      (mapHomotopyCategory g).map ((mapHomotopyCategory f).map (homMk e)) ≫
          eqToHom (congrArg HomotopyCategory.mk (section_app_zero h y)) =
        eqToHom (congrArg HomotopyCategory.mk (section_app_zero h x)) ≫ homMk e := by
    have hofEq : ∀ {x' y' : A _⦋0⦌} (hx : x = x') (hy : y = y') (ed : Edge x y),
        homMk (ed.ofEq hx hy) = eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk ed ≫
          eqToHom (congrArg HomotopyCategory.mk hy) := by
      intro x' y' hx hy ed
      subst hx hy
      rw [show ed.ofEq rfl rfl = ed from Edge.ext rfl]
      simp
    have hsec : e.map (f ≫ g) = e.ofEq (section_app_zero h x).symm (section_app_zero h y).symm := by
      ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋1⦌)) e.edge
    have hmap : (mapHomotopyCategory g).map ((mapHomotopyCategory f).map (homMk e)) =
        homMk (e.map (f ≫ g)) := rfl
    rw [hmap, hsec, hofEq, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
  have hφ : φ = homMk (e.ofEq rfl rfl : Edge a b) := he.symm
  rw [hφ]
  exact hEdge _

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_unit_map_of_section_and_bijective {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory]
    (r : B ⟶ A) (R : A ⟶ B) (hsec : R ≫ r = 𝟙 A)
    (η : AdjunctionUnitTransformation r R) (hη : η.IsUnit) (u : B _⦋0⦌)
    (hbij : ∀ w : A _⦋0⦌,
      Function.Bijective ((mapHomotopyCategory r).map
        (X := HomotopyCategory.mk u) (Y := HomotopyCategory.mk (R.app (op ⦋0⦌) w)))) :
    IsIso (homMk ((η.component u).map r)) := by
  let hr := mapHomotopyCategory r
  let hR := mapHomotopyCategory R
  let eEq : HomotopyCategory.mk (r.app (op ⦋0⦌) (R.app (op ⦋0⦌) (r.app (op ⦋0⦌) u))) ≅
      HomotopyCategory.mk (r.app (op ⦋0⦌) u) :=
    eqToIso (congrArg HomotopyCategory.mk (section_app_zero hsec (r.app (op ⦋0⦌) u)))
  let f : HomotopyCategory.mk (r.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk (r.app (op ⦋0⦌) u) :=
    homMk ((η.component u).map r) ≫ eEq.hom
  have hpre (w : A _⦋0⦌) :
      Function.Bijective (fun φ : HomotopyCategory.mk (r.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk w ↦
        f ≫ φ) := by
    have h1 := η.bijective_component_comp hη u w
    have h2 := hbij w
    let ew : HomotopyCategory.mk (r.app (op ⦋0⦌) (R.app (op ⦋0⦌) w)) ≅ HomotopyCategory.mk w :=
      eqToIso (congrArg HomotopyCategory.mk (section_app_zero hsec w))
    have h3 : Function.Bijective (fun ψ :
        HomotopyCategory.mk (r.app (op ⦋0⦌) u) ⟶
          HomotopyCategory.mk (r.app (op ⦋0⦌) (R.app (op ⦋0⦌) w)) ↦
        ψ ≫ ew.hom) :=
      ⟨fun a b hab ↦ (cancel_mono ew.hom).1 hab, fun b ↦ ⟨b ≫ ew.inv, by simp⟩⟩
    have hfun : (fun φ : HomotopyCategory.mk (r.app (op ⦋0⦌) u) ⟶ HomotopyCategory.mk w ↦
        f ≫ φ) = (fun ψ ↦ ψ ≫ ew.hom) ∘ (fun χ ↦ hr.map χ) ∘
        (fun φ ↦ homMk (η.component u) ≫ hR.map φ) := by
      funext φ
      dsimp only [Function.comp_apply, f]
      change (homMk ((η.component u).map r) ≫ eEq.hom) ≫ φ =
        hr.map (homMk (η.component u) ≫ hR.map φ) ≫ ew.hom
      rw [hr.map_comp, Category.assoc, Category.assoc]
      exact congrArg (homMk ((η.component u).map r) ≫ ·) (section_map_edge hsec φ).symm
    rw [hfun]
    exact h3.comp (h2.comp h1)
  obtain ⟨g, hg⟩ := (hpre (r.app (op ⦋0⦌) u)).2 (𝟙 _)
  dsimp only at hg
  have hgf : g ≫ f = 𝟙 _ := (hpre (r.app (op ⦋0⦌) u)).1 (by
    change f ≫ g ≫ f = f ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.id_comp, Category.comp_id])
  have hfIso : IsIso f := ⟨g, hg, hgf⟩
  exact (isIso_comp_right_iff (homMk ((η.component u).map r)) eEq.hom).1 hfIso

/-- For any coskeleton right adjoint `R : SimplicialCoskeleton.RightExtension k X` and any unit
transformation `η` with `η.IsUnit`, the component `η_U : U ⟶ cosk_k U` is a `k`-coskeleton unit
in the sense of `IsCoskeletonUnit`. -/
theorem isCoskeletonUnit_adjunctionUnit {X : SSet.{u}} [X.Quasicategory] {k : WithBot ℕ}
    (R : SimplicialCoskeleton.RightExtension k X)
    (η : AdjunctionUnitTransformation (SimplicialCoskeleton.restriction k X) R.extension)
    (hη : η.IsUnit) (U : SimplicialObjectIn X) :
    IsCoskeletonUnit k
      (η.component (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (SimplicialCoskeleton.truncatedIndex.{u} k).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom (simplexCategoryNerve.{u}).op).obj X).Quasicategory := quasicategory_ihom _ X
  let : ((ihom (SimplicialCoskeleton.truncatedIndex.{u} k)).obj X).Quasicategory :=
    quasicategory_ihom _ X
  let u := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U
  let r := SimplicialCoskeleton.restriction k X
  refine ⟨fun x ↦ R.pointwise (r.app (op ⦋0⦌) u) x,
    isIso_unit_map_of_section_and_bijective r R.extension R.restriction_eq η hη u fun w ↦ ?_⟩
  obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective
    (R.extension.app (op ⦋0⦌) w)
  have hP : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) G := by
    have := R.pointwise w
    rwa [← hG, Equiv.symm_apply_apply] at this
  rw [← hG]
  exact bijective_mapHomotopyCategory_pre_of_isPointwiseRightKan
    (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) U G hP

/-! ### Section 3: Hypercoverings and effective hypercoverings (HTT Definition 6.5.3.2) -/

/-- **HTT Definition 6.5.3.2.** A simplicial object `U : SimplicialObjectIn X` is a *hypercovering*
if for every `n : ℕ`, there exists an `(n - 1)`-coskeleton unit morphism `α : U ⟶ V` whose
degree-`n` component `α_n : U_n ⟶ V_n` is an effective epimorphism. -/
@[expose] def IsHypercovering {X : SSet.{u}} (U : SimplicialObjectIn X) : Prop :=
  ∀ n : ℕ, ∃ (v : (simplicialObjectCategory X) _⦋0⦌)
    (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) v),
    IsCoskeletonUnit (coskeletonPrevDegree n) α ∧
    IsEffectiveEpimorphism (α.map (evalAtDegree X n))

/-- **HTT Definition 6.5.3.2.** A simplicial object `U : SimplicialObjectIn X` is an *effective
hypercovering* if it is a hypercovering and its geometric realization (colimit) is a final object
of `X`. -/
@[expose] def IsEffectiveHypercovering {X : SSet.{u}} (U : SimplicialObjectIn X) : Prop :=
  IsHypercovering U ∧
    ∃ V : AugmentedSimplicialObjectIn X,
      IsGeometricRealization U V ∧ IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex)

/-- Every effective hypercovering is a hypercovering. -/
theorem IsEffectiveHypercovering.isHypercovering {X : SSet.{u}} {U : SimplicialObjectIn X}
    (hU : IsEffectiveHypercovering U) : IsHypercovering U :=
  hU.1

/-- Given a family of coskeleton right adjoints and adjunction units for all cutoffs `n - 1`, a
simplicial object `U` is a hypercovering if and only if for every `n : ℕ`, the degree-`n` component
of the unit map `U_n ⟶ (cosk_{n-1} U)_n` is an effective epimorphism. -/
theorem isHypercovering_iff_of_units {X : SSet.{u}} [X.Quasicategory] (U : SimplicialObjectIn X)
    (R : ∀ n : ℕ, SimplicialCoskeleton.RightExtension (coskeletonPrevDegree n) X)
    (η : ∀ n : ℕ, AdjunctionUnitTransformation
      (SimplicialCoskeleton.restriction (coskeletonPrevDegree n) X) (R n).extension)
    (hη : ∀ n : ℕ, (η n).IsUnit) :
    IsHypercovering U ↔
      ∀ n : ℕ, IsEffectiveEpimorphism
        (((η n).component (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)).map
          (evalAtDegree X n)) := by
  constructor
  · intro hU n
    obtain ⟨v, α, hα, hepi⟩ := hU n
    exact (hα.isEffectiveEpimorphism_degree_iff
      (isCoskeletonUnit_adjunctionUnit (R n) (η n) (hη n) U) n).1 hepi
  · intro h n
    exact ⟨_, (η n).component _, isCoskeletonUnit_adjunctionUnit (R n) (η n) (hη n) U, h n⟩

/-- When `X` admits countable limits (in particular when `X` is an ∞-topos), `U` is a hypercovering
if and only if for every `n : ℕ`, every `RightExtension (coskeletonPrevDegree n) X`, and every
adjunction unit `η`, the degree-`n` component of `η_U` is an effective epimorphism. -/
theorem isHypercovering_iff_forall_rightExtension {X : SSet.{u}} [X.Quasicategory]
    (hX : SimplicialCoskeleton.AdmitsCountableLimits X) (U : SimplicialObjectIn X) :
    IsHypercovering U ↔
      ∀ (n : ℕ) (R : SimplicialCoskeleton.RightExtension (coskeletonPrevDegree n) X)
        (η : AdjunctionUnitTransformation
          (SimplicialCoskeleton.restriction (coskeletonPrevDegree n) X) R.extension),
        η.IsUnit →
          IsEffectiveEpimorphism
            ((η.component (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)).map
              (evalAtDegree X n)) := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialObjectCategory X).Quasicategory := quasicategory_ihom _ X
  constructor
  · intro hU n R η hη
    obtain ⟨v, α, hα, hepi⟩ := hU n
    exact (hα.isEffectiveEpimorphism_degree_iff
      (isCoskeletonUnit_adjunctionUnit R η hη U) n).1 hepi
  · intro h n
    obtain ⟨R⟩ := SimplicialCoskeleton.nonempty_rightExtension (coskeletonPrevDegree n) X hX
    let : (SimplicialCoskeleton.truncatedIndex.{u} (coskeletonPrevDegree n)).Quasicategory :=
      fullSubcategory_quasicategory _
    let : ((ihom (SimplicialCoskeleton.truncatedIndex.{u} (coskeletonPrevDegree n))).obj X).Quasicategory :=
      quasicategory_ihom _ X
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction
    exact ⟨_, η.component _, isCoskeletonUnit_adjunctionUnit R η hη U, h n R η hη⟩

section

universe v

-- Countable-diagram limit transport in `PresheafAmbient.presheaves.{u, v} C` at an arbitrary
-- ambient universe `v`, retaining the literal diagram and cone in `SSet.{max (u + 1) v}`.
set_option backward.isDefEq.respectTransparency false in
private theorem presheaves_small_limit (C : SSet.{u})
    (K : SSet.{max (u + 1) v}) [FunctorToTypes.Small.{u} K] [FunctorToTypes.Small.{u + 1} K]
    (d : K ⟶ PresheafAmbient.presheaves.{u, v} C) :
    ∃ q : simplicialLeftCone K ⟶ PresheafAmbient.presheaves.{u, v} C,
      simplicialLeftConeDiagram.app K ≫ q = d ∧ IsLimitDiagram q := by
  let F := IndAmbient.lift.{u + 1, v}
  let P₀ : SSet.{u + 1} := printedPresheaves C
  let P : SSet.{max (u + 1) v} := F.obj P₀
  let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
  let eK : F.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, v} K
  let : FunctorToTypes.Small.{u} K₀ := fun n ↦
    let : Small.{u} (K.obj n) := inferInstance
    small_of_injective ((eK.app n).toEquiv.injective.comp ULift.up_injective)
  let ff := LeanFormalizations.Quasicategories.fullyFaithfulSSetULift.{u + 1, v}
  let d₀ : K₀ ⟶ P₀ := ff.preimage (eK.hom ≫ d)
  have hd₀ : F.map d₀ = eK.hom ≫ d := ff.map_preimage _
  obtain ⟨c₀, hc₀, hLim₀⟩ :=
    exists_limitDiagram_functorSimplicialSet (A := (SSet.uliftFunctor.{u + 1, u}).obj C.op)
      (D := spaces.{u}) d₀ fun a ↦ by
        obtain ⟨c, hc, _, hLim⟩ := exists_limitDiagram_spaces (d₀ ≫ evalAtVertex a spaces.{u})
        exact ⟨c, hc, hLim⟩
  let qOp0 : simplicialRightCone (F.obj K₀.op) ⟶ F.obj P₀.op :=
    IndAmbient.liftCone.{u + 1, v} (oppositeLimitConeDiagram c₀)
  have hqOp0Col : IsColimitDiagram qOp0 :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, v} (oppositeLimitConeDiagram c₀)).2
      ((isLimitDiagram_iff_isColimitDiagram_opposite c₀).1 hLim₀)
  let eOpK : (F.obj K₀).op ≅ F.obj K₀.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eOpP : F.obj P₀.op ≅ P.op :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)
  let eKOp : K.op ≅ F.obj K₀.op := SSet.opFunctor.mapIso eK.symm ≪≫ eOpK
  let qOp : simplicialRightCone K.op ⟶ P.op :=
    simplicialRightConeFunctor.map eKOp.hom ≫ qOp0 ≫ eOpP.hom
  have hqOpCol : IsColimitDiagram qOp := by
    let : P₀.Quasicategory := functorSimplicialSet_quasicategory _ _
    let : P₀.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    let : (F.obj P₀.op).Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀.op).2 inferInstance
    let : P.Quasicategory :=
      (LeanFormalizations.Quasicategories.quasicategory_ulift_iff P₀).2 inferInstance
    let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    have h1 : IsColimitDiagram (simplicialRightConeFunctor.map eKOp.hom ≫ qOp0) :=
      ((isCofinal_of_isIso eKOp.hom).isColimitDiagram_reindex_iff qOp0).2 hqOp0Col
    have h2 : IsColimitDiagram ((simplicialRightConeFunctor.map eKOp.hom ≫ qOp0) ≫ eOpP.hom) :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso eOpP.hom) _).2 h1
    simpa only [qOp, Category.assoc] using h2
  let q : simplicialLeftCone K ⟶ P :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage ((simplicialLeftConeOpIso K).hom ≫ qOp)
  have hqOp : oppositeLimitConeDiagram q = qOp := by
    change (simplicialLeftConeOpIso K).inv ≫ SSet.opEquivalence.functor.map q = qOp
    rw [SSet.opEquivalence.fullyFaithfulFunctor.map_preimage]
    exact Iso.inv_hom_id_assoc (simplicialLeftConeOpIso K) qOp
  have hqLim : IsLimitDiagram q :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q).2 (hqOp.symm ▸ hqOpCol)
  have hqBase : simplicialLeftConeDiagram.app K ≫ q = d := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) = SSet.opFunctor.map d
    rw [SSet.opFunctor.map_comp, ← simplicialLeftConeOpIso_inv_diagram, Category.assoc]
    change simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q = SSet.opFunctor.map d
    rw [hqOp]
    dsimp only [qOp]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
      Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app _),
      IndAmbient.liftCone_diagram]
    have h2 : simplicialRightConeDiagram.app K₀.op ≫ oppositeLimitConeDiagram c₀ =
        SSet.opFunctor.map d₀ := by
      rw [oppositeLimitConeDiagram, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
        ← SSet.opFunctor.map_comp, hc₀]
    have h2' : F.map (simplicialRightConeDiagram.app K₀.op ≫ oppositeLimitConeDiagram c₀) =
        F.map (SSet.opFunctor.map d₀) := congrArg F.map h2
    rw [h2']
    have hcomm : eOpK.hom ≫ F.map (SSet.opFunctor.map d₀) ≫ eOpP.hom =
        SSet.opFunctor.map (F.map d₀) := by
      ext n x
      rfl
    change (SSet.opFunctor.map eK.inv ≫ eOpK.hom) ≫ F.map (SSet.opFunctor.map d₀) ≫ eOpP.hom = _
    rw [Category.assoc, hcomm, hd₀, SSet.opFunctor.map_comp, ← Category.assoc,
      ← SSet.opFunctor.map_comp, Iso.inv_hom_id, SSet.opFunctor.map_id, Category.id_comp]
  exact ⟨q, hqBase, hqLim⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every ∞-topos (at any site universe `u` and independent ambient universe `v`) admits countable
limits, so `SimplicialCoskeleton.nonempty_rightExtension` and
`isHypercovering_iff_forall_rightExtension` apply directly to every ∞-topos. -/
theorem IsInfinityTopos.admitsCountableLimits {X : SSet.{max (u + 1) v}}
    (hX : IsInfinityTopos.{u, v} X) :
    SimplicialCoskeleton.AdmitsCountableLimits X := by
  obtain ⟨C, _, L, R, hAdj, hR, _, _, hκ⟩ := hX
  let : X.Quasicategory := by
    obtain ⟨M, -, -⟩ := id hAdj
    exact M.targetQuasicategory
  let : (PresheafAmbient.presheaves.{u, v} C).Quasicategory := hκ.sourceQuasicategory
  intro K hK d
  have hCount (n : SimplexCategoryᵒᵖ) : Countable (K.obj n) := by
    let : Fact (Cardinal.aleph.{max (u + 1) v} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
    have hlt := hasCardinalLT_degree_of_isKappaSmall hK n.unop.len
    rw [hasCardinalLT_iff_cardinal_mk_lt] at hlt
    have hle : Cardinal.mk (K.obj n) ≤ Cardinal.aleph0.{max (u + 1) v} :=
      Order.le_of_lt_succ (by rwa [Cardinal.succ_aleph0])
    exact Cardinal.mk_le_aleph0_iff.1 hle
  let : FunctorToTypes.Small.{u} K := fun n ↦ by
    let : Countable (K.obj n) := hCount n
    infer_instance
  let : FunctorToTypes.Small.{u + 1} K := fun n ↦ by
    let : Countable (K.obj n) := hCount n
    infer_instance
  obtain ⟨q, hq, hqLim⟩ := presheaves_small_limit.{u, v} C K (d ≫ R)
  exact ReflectiveTargetLimits.exists_target_limit_of_supplied hAdj hR d q hq hqLim

end

set_option backward.isDefEq.respectTransparency false in
/-- Any geometric realization of an effective hypercovering has a final augmentation vertex. -/
theorem IsEffectiveHypercovering.isFinal_of_isGeometricRealization {X : SSet.{u}} [X.Quasicategory]
    {U : SimplicialObjectIn X} (hU : IsEffectiveHypercovering U)
    {V : AugmentedSimplicialObjectIn X} (hV : IsGeometricRealization U V) :
    IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex) := by
  obtain ⟨-, W, hW, hWFinal⟩ := hU
  let cV := geometricRealizationVertexEquiv U ⟨V, hV.1⟩
  let cW := geometricRealizationVertexEquiv U ⟨W, hW.1⟩
  have hMemV : cV ∈ (geometricRealizations U).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ cV).2 ((isGeometricRealization_iff_isInfinityColimit U V hV.1).1 hV)
  have hMemW : cW ∈ (geometricRealizations U).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero _ cW).2 ((isGeometricRealization_iff_isInfinityColimit U W hW.1).1 hW)
  obtain ⟨hKan, hTriv⟩ := geometricRealizations_contractibleKan ⟨W, hW⟩
  let G := (geometricRealizations U : SSet.{u})
  let : G.KanComplex := hKan
  let : G.Quasicategory := inferInstance
  let w0 : G _⦋0⦌ := ⟨cW, hMemW⟩
  let v0 : G _⦋0⦌ := ⟨cV, hMemV⟩
  have hFinG (z : G _⦋0⦌) : IsFinal G z := by
    intro n f _
    have hLift := ((trivialKanFibrations_iff _).1 hTriv (n + 1)).sq_hasLift
      (⟨terminal.hom_ext _ _⟩ : CommSq f (boundary (n + 1)).ι (terminal.from G) (terminal.from Δ[n + 1]))
    obtain ⟨⟨l, hl, -⟩⟩ := hLift
    exact ⟨l, hl⟩
  obtain ⟨e1, h1s, h1t⟩ := (hFinG v0).exists_hom w0
  obtain ⟨e2, h2s, h2t⟩ := (hFinG w0).exists_hom v0
  obtain ⟨htV⟩ := ((isTruncatedObject_neg_two_iff_isHFinal v0).1
    ((isTruncatedObject_neg_two_iff_isFinal v0).2 (hFinG v0))).isTerminal_homotopyCategory
  obtain ⟨htW⟩ := ((isTruncatedObject_neg_two_iff_isHFinal w0).1
    ((isTruncatedObject_neg_two_iff_isFinal w0).2 (hFinG w0))).isTerminal_homotopyCategory
  let eG : Edge w0 v0 := Edge.mk e1 h1s h1t
  let eG' : Edge v0 w0 := Edge.mk e2 h2s h2t
  let isoG : HomotopyCategory.mk w0 ≅ HomotopyCategory.mk v0 :=
    ⟨homMk eG, homMk eG', htW.hom_ext _ _, htV.hom_ext _ _⟩
  let proj : G ⟶ X := (geometricRealizations U).ι ≫ simplicialUndercategoryProjection U
  have hProj (A : AugmentedSimplicialObjectIn X) (hA : A.forget = U)
      (a0 : G _⦋0⦌) (ha : a0.val = geometricRealizationVertexEquiv U ⟨A, hA⟩) :
      proj.app (op ⦋0⦌) a0 = A.app (op ⦋0⦌) augmentedEmptyVertex := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp]
    change SSet.yonedaEquiv.symm a0.val ≫ simplicialUndercategoryProjection U = _
    rw [ha, simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val,
      geometricRealizationVertexEquiv_apply, augmentedSimplicialObjectConeEquiv_inr,
      AugmentedSimplicialObjectIn.augmentationVertex]
    change SSet.const augmentedEmptyVertex ≫ A = _
    rw [SSet.const_comp, SSet.yonedaEquiv_symm_zero]
  have hProjW := hProj W hW.1 w0 rfl
  have hProjV := hProj V hV.1 v0 rfl
  have hIsoX : Nonempty (HomotopyCategory.mk (W.app (op ⦋0⦌) augmentedEmptyVertex) ≅
      HomotopyCategory.mk (V.app (op ⦋0⦌) augmentedEmptyVertex)) := by
    let iso1 : HomotopyCategory.mk (proj.app (op ⦋0⦌) w0) ≅
        HomotopyCategory.mk (proj.app (op ⦋0⦌) v0) :=
      (mapHomotopyCategory proj).mapIso isoG
    exact ⟨eqToIso (congrArg HomotopyCategory.mk hProjW.symm) ≪≫ iso1 ≪≫
      eqToIso (congrArg HomotopyCategory.mk hProjV)⟩
  exact isFinal_of_nonempty_iso hWFinal hIsoX

/-- Given a geometric realization `V` of `U`, `U` is an effective hypercovering if and only if `U`
is a hypercovering and the augmentation vertex of `V` is final in `X`. -/
theorem isEffectiveHypercovering_iff_of_isGeometricRealization {X : SSet.{u}} [X.Quasicategory]
    {U : SimplicialObjectIn X} {V : AugmentedSimplicialObjectIn X}
    (hV : IsGeometricRealization U V) :
    IsEffectiveHypercovering U ↔
      IsHypercovering U ∧ IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex) :=
  ⟨fun h ↦ ⟨h.1, h.isFinal_of_isGeometricRealization hV⟩,
    fun ⟨hHyp, hFin⟩ ↦ ⟨hHyp, V, hV, hFin⟩⟩

/-! ### Section 4: Low-degree identifications and Čech nerves (HTT Remark 6.5.3.3) -/

/-! #### Section 4A: Degree `0` (`cosk_{-1} U` and `U₀ ⟶ 1_X`) -/

set_option backward.isDefEq.respectTransparency false in
/-- A left cone over an empty simplicial set is a limit diagram if and only if its apex is a final
object of `X`. -/
private theorem isLimitDiagram_of_isEmpty {K X : SSet.{u}}
    (hK : ∀ d : SimplexCategoryᵒᵖ, IsEmpty (K.obj d))
    (q : simplicialLeftCone K ⟶ X) :
    IsLimitDiagram q ↔ IsFinal X (limitConeApex q) := by
  have hInitK : Limits.IsInitial K :=
    Limits.IsInitial.ofUniqueHom
      (fun Y ↦ { app := fun d ↦ ↾fun x ↦ (hK d).elim x
                 naturality := fun _ _ _ ↦ by ext x; exact (hK _).elim x })
      (fun _ _ ↦ by ext d x; exact (hK d).elim x)
  have hInitKop : Limits.IsInitial K.op := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact hInitK.isInitialObj SSet.opFunctor
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  rw [isColimitDiagram_iff_isInitial_of_isInitial hInitKop (oppositeLimitConeDiagram q),
    isInitial_iff_isFinal_op]
  have hApex : SSet.yonedaEquiv
      (simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫ oppositeLimitConeDiagram q) =
      SSet.opObjEquiv.symm (limitConeApex q) := by
    rw [oppositeLimitConeDiagram, ← Category.assoc]
    have h1 : simplicialJoinInr K.op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso K).inv =
        (stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) := by
      rw [Iso.comp_inv_eq]
      dsimp only [simplicialLeftConeOpIso]
      rw [Iso.trans_hom, Functor.mapIso_hom]
      have h2 : SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom =
          simplicialJoinInr K.op (Δ[0] : SSet.{u}).op :=
        LeanFormalizations.Quasicategories.simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) K
      change simplicialJoinInr K.op (Δ[0] : SSet.{u}) =
        (((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K)) ≫
          (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom) ≫
        simplicialJoinBifunctor.map ((Iso.refl K.op).prod (stdSimplex.opIso.{u} ⦋0⦌)).hom
      have h3 : simplicialJoinInr K.op (Δ[0] : SSet.{u}).op ≫
          simplicialJoinBifunctor.map ((Iso.refl K.op).prod (stdSimplex.opIso.{u} ⦋0⦌)).hom =
          (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ simplicialJoinInr K.op (Δ[0] : SSet.{u}) :=
        simplicialJoinInr_naturality (𝟙 K.op) (stdSimplex.opIso.{u} ⦋0⦌).hom
      rw [Category.assoc (stdSimplex.opIso.{u} ⦋0⦌).inv, h2,
        Category.assoc (stdSimplex.opIso.{u} ⦋0⦌).inv, h3, Iso.inv_hom_id_assoc]
    rw [h1, Category.assoc, ← SSet.opFunctor.map_comp]
    exact LeanFormalizations.Quasicategories.yonedaEquiv_map_op (simplicialJoinInl _ K ≫ q)
  rw [hApex]
  change IsFinal X.op.op (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (limitConeApex q))) ↔ _
  let hInv := (SSet.opFunctorCompOpFunctorIso.{u}.app X)
  have hEq : hInv.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (limitConeApex q))) =
      limitConeApex q := by
    let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm (limitConeApex q)
    let pt0 : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
    have hNat := ConcreteCategory.congr_hom
      (NatTrans.congr_app (SSet.opFunctorCompOpFunctorIso.{u}.hom.naturality s) (op ⦋0⦌))
      (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm pt0))
    have h0 : (SSet.opFunctorCompOpFunctorIso.{u}.hom.app (Δ[0] : SSet.{u})).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm pt0)) = pt0 :=
      stdSimplex.obj₀Equiv.injective (Fin.ext (by omega))
    have hs : s.app (op ⦋0⦌) pt0 = limitConeApex q := by
      have := Equiv.apply_symm_apply (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)) (limitConeApex q)
      exact this
    have hop : (SSet.opFunctor.map (SSet.opFunctor.map s)).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm pt0)) =
        SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (limitConeApex q)) := by
      apply SSet.opObjEquiv.injective; apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hs
    simp only [NatTrans.comp_app, Functor.comp_map, Functor.id_map, types_comp_apply] at hNat
    change (SSet.opFunctorCompOpFunctorIso.{u}.hom.app X).app (op ⦋0⦌)
        (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (limitConeApex q))) = limitConeApex q
    exact (congrArg ((SSet.opFunctorCompOpFunctorIso.{u}.hom.app X).app (op ⦋0⦌)) hop.symm).trans
      (hNat.trans ((congrArg (s.app (op ⦋0⦌)) h0).trans hs))
  have hEq' : hInv.inv.app (op ⦋0⦌) (limitConeApex q) =
      SSet.opObjEquiv.symm (SSet.opObjEquiv.symm (limitConeApex q)) :=
    (congrArg (hInv.inv.app (op ⦋0⦌)) hEq.symm).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hInv.hom_inv_id (op ⦋0⦌)) _)
  constructor
  · intro h
    exact hEq ▸ IsFinal.map_iso h hInv
  · intro h
    exact hEq' ▸ IsFinal.map_iso h hInv.symm

private theorem const_app_zero {A X : SSet.{u}} (t : X _⦋0⦌) (x : A _⦋0⦌) :
    (SSet.const t : A ⟶ X).app (op ⦋0⦌) x = t := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op t = t
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id, X.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isEmpty_truncatedIndex_bot (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((SimplicialCoskeleton.truncatedIndex.{u} ⊥).obj d) := by
  refine ⟨fun x ↦ ?_⟩
  have h := x.property (SimplexCategory.const ⦋0⦌ d.unop 0)
  let y := ((simplexCategoryNerve.{u}).op).map (SimplexCategory.const ⦋0⦌ d.unop 0).op x.val
  have hy : y = SSet.opObjEquiv.symm (SSet.opObjEquiv y) := (Equiv.symm_apply_apply _ _).symm
  change SimplicialCoskeleton.diagramDegreeAtMost.{u} ⊥ (HomotopyCategory.mk y) at h
  rw [SimplicialCoskeleton.diagramDegreeAtMost, hy, PointwiseKanExtension.oppositeObjectProperty_mk] at h
  exact WithBot.not_coe_le_bot _ h

private theorem isEmpty_relativeCoLink_bot (x : (simplexCategoryNerve.{u}).op _⦋0⦌)
    (d : SimplexCategoryᵒᵖ) :
    IsEmpty ((PointwiseKanExtension.relativeCoLink (SimplicialCoskeleton.inclusion.{u} ⊥)
      (SSet.yonedaEquiv.symm x)).obj d) :=
  ⟨fun z ↦ (isEmpty_truncatedIndex_bot d).elim
    ((pullback.snd (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x))
      (SimplicialCoskeleton.inclusion.{u} ⊥)).app d z)⟩

/-- **HTT Remark 6.5.3.3 (degree `0`, coskeletality).** A simplicial object `V` is `(-1)`-coskeletal
(a pointwise right Kan extension from `Δ_{≤ -1} = ∅`) if and only if every object `V_m` is final
in `X`. -/
theorem isPointwiseRightKan_bot_iff {X : SSet.{u}} (V : SimplicialObjectIn X) :
    IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} ⊥) V ↔
      ∀ m : ℕ, IsFinal X (SSet.yonedaEquiv (V.degree m)) := by
  have hApex (m : ℕ) : limitConeApex
      (PointwiseKanExtension.inducedRightCommaCone (SimplicialCoskeleton.diagramDegreeAtMost.{u} ⊥)
        V (simplexVertex.{u} m)) = SSet.yonedaEquiv (V.degree m) := by
    rw [limitConeApex, PointwiseKanExtension.inducedRightCommaCone, ← Category.assoc,
      PointwiseKanExtension.coLinkEvaluation_inl, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SimplicialObjectIn.yonedaEquiv_degree]
    rfl
  constructor
  · intro hV m
    have hm := (isLimitDiagram_of_isEmpty (isEmpty_relativeCoLink_bot (simplexVertex.{u} m))
      (PointwiseKanExtension.inducedRightCommaCone (SimplicialCoskeleton.diagramDegreeAtMost.{u} ⊥)
        V (simplexVertex.{u} m))).1 (hV (simplexVertex.{u} m))
    exact hApex m ▸ hm
  · intro hV x
    obtain ⟨m, rfl⟩ := exists_eq_simplexVertex x
    refine (isLimitDiagram_of_isEmpty (isEmpty_relativeCoLink_bot (simplexVertex.{u} m)) _).2 ?_
    exact (hApex m).symm ▸ hV m

/-- Every morphism `α : u ⟶ v` in `simplicialObjectCategory X` restricts to an equivalence on the
empty truncated index `truncatedIndex ⊥`. -/
private theorem isIso_restriction_bot {X : SSet.{u}}
    {u v : (simplicialObjectCategory X) _⦋0⦌} (α : Edge u v) :
    IsIso (homMk (α.map (SimplicialCoskeleton.restriction ⊥ X))) := by
  let A := SimplicialCoskeleton.truncatedIndex.{u} ⊥
  have hSub (k : ℕ) : Subsingleton (((ihom A).obj X) _⦋k⦌) := by
    constructor
    intro a b
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    ext d z
    exact (isEmpty_truncatedIndex_bot d).elim z.1
  have hvEq : (SimplicialCoskeleton.restriction ⊥ X).app (op ⦋0⦌) u =
      (SimplicialCoskeleton.restriction ⊥ X).app (op ⦋0⦌) v :=
    Subsingleton.elim _ _
  have haux : ∀ {a b : ((ihom A).obj X) _⦋0⦌} (hab : a = b) (e : Edge a b),
      IsIso (homMk e) := by
    intro a b hab e
    subst hab
    have he : e = Edge.id a := Edge.ext (Subsingleton.elim _ _)
    rw [he, SSet.HomotopyCategory.homMk_id]
    infer_instance
  exact haux hvEq _

/-- An edge `α : u ⟶ v` is a `(-1)`-coskeleton unit if and only if every degree `v_m` of its target
is a final object of `X`. -/
theorem isCoskeletonUnit_bot_iff {X : SSet.{u}}
    {u v : (simplicialObjectCategory X) _⦋0⦌} (α : Edge u v) :
    IsCoskeletonUnit ⊥ α ↔
      ∀ m : ℕ, IsFinal X ((evalAtDegree X m).app (op ⦋0⦌) v) := by
  obtain ⟨(V : SimplicialObjectIn X), rfl⟩ :=
    (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective v
  constructor
  · intro h m
    rw [evalAtDegree_app_functionSpaceVertexEquiv]
    have hV := h.1
    rw [Equiv.symm_apply_apply] at hV
    exact (isPointwiseRightKan_bot_iff V).1 hV m
  · intro h
    refine ⟨?_, isIso_restriction_bot α⟩
    rw [Equiv.symm_apply_apply]
    refine (isPointwiseRightKan_bot_iff V).2 fun m ↦ ?_
    rw [← evalAtDegree_app_functionSpaceVertexEquiv V m]
    exact h m

/-- **HTT Remark 6.5.3.3 (degree `0`).** The target of any `(-1)`-coskeleton unit is final in every
degree (in particular, degree `0`). -/
theorem isFinal_of_isCoskeletonUnit_bot {X : SSet.{u}}
    {u v : (simplicialObjectCategory X) _⦋0⦌} {α : Edge u v}
    (hα : IsCoskeletonUnit ⊥ α) (m : ℕ) :
    IsFinal X ((evalAtDegree X m).app (op ⦋0⦌) v) :=
  (isCoskeletonUnit_bot_iff α).1 hα m

/-- **HTT Remark 6.5.3.3 (degree `0`).** For any `(-1)`-coskeleton right adjoint `R`, the object
`(cosk_{-1} U)_0` is a final object of `X`. -/
theorem isFinal_coskeleton_bot_degree_zero {X : SSet.{u}}
    (R : SimplicialCoskeleton.RightExtension ⊥ X) (U : SimplicialObjectIn X) :
    IsFinal X ((evalAtDegree X 0).app (op ⦋0⦌)
      (R.coskeleton.app (op ⦋0⦌) (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U))) := by
  let v := R.coskeleton.app (op ⦋0⦌) (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
  obtain ⟨V, hV⟩ := (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective v
  have hKan : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} ⊥) V := by
    intro x
    have hp := R.pointwise ((SimplicialCoskeleton.restriction ⊥ X).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) x
    have hv' : R.extension.app (op ⦋0⦌) ((SimplicialCoskeleton.restriction ⊥ X).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) = v := rfl
    rw [hv', ← hV, Equiv.symm_apply_apply] at hp
    exact hp
  change IsFinal X ((evalAtDegree X 0).app (op ⦋0⦌) v)
  rw [← hV, evalAtDegree_app_functionSpaceVertexEquiv]
  exact (isPointwiseRightKan_bot_iff V).1 hKan 0

/-- **HTT Remark 6.5.3.3 (degree `0`).** Let `t` be any final object of `X` and `f : U₀ ⟶ t` any
morphism. Then the `n = 0` hypercovering condition for `U` holds if and only if `f` is an effective
epimorphism. -/
theorem isHypercovering_degree_zero_iff {X : SSet.{u}} [X.Quasicategory]
    (U : SimplicialObjectIn X) {t : X _⦋0⦌} (ht : IsFinal X t)
    (f : Edge (SSet.yonedaEquiv (U.degree 0)) t) :
    (∃ (v : (simplicialObjectCategory X) _⦋0⦌)
        (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) v),
        IsCoskeletonUnit ⊥ α ∧ IsEffectiveEpimorphism (α.map (evalAtDegree X 0))) ↔
      IsEffectiveEpimorphism f := by
  obtain ⟨htTerm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  constructor
  · rintro ⟨v, α, hα, hepi⟩
    have hv0 : IsFinal X ((evalAtDegree X 0).app (op ⦋0⦌) v) :=
      isFinal_of_isCoskeletonUnit_bot hα 0
    obtain ⟨hvTerm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hv0)).isTerminal_homotopyCategory
    let jIso : HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌) v) ≅ HomotopyCategory.mk t :=
      hvTerm.uniqueUpToIso htTerm
    let iIso : HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌)
        (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0)) :=
      eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv U 0))
    have hHom := areHomotopic_of_commSq (f := α.map (evalAtDegree X 0)) (g := f)
      iIso jIso (htTerm.hom_ext _ _)
    exact (isEffectiveEpimorphism_iff_of_areHomotopic hHom).1 hepi
  · intro hf
    let : (simplicialObjectCategory X).Quasicategory := quasicategory_ihom _ X
    let cV := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X
      (SSet.const t : SimplicialObjectIn X)
    have hcVFinal : IsFinal (simplicialObjectCategory X) cV := by
      refine SliceClassification.isFinal_functor_of_pointwise fun x ↦ ?_
      obtain ⟨m, rfl⟩ := exists_eq_simplexVertex x
      change IsFinal X ((evalAtDegree X m).app (op ⦋0⦌) cV)
      rw [evalAtDegree_app_functionSpaceVertexEquiv, SimplicialObjectIn.yonedaEquiv_degree,
        const_app_zero]
      exact ht
    obtain ⟨e, hes, het⟩ := hcVFinal.exists_hom
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
    let α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) cV :=
      Edge.mk e hes het
    have hα : IsCoskeletonUnit ⊥ α := (isCoskeletonUnit_bot_iff α).2 fun m ↦ by
      rw [evalAtDegree_app_functionSpaceVertexEquiv, SimplicialObjectIn.yonedaEquiv_degree,
        const_app_zero]
      exact ht
    let iIso : HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0)) ≅
        HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌)
          (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) :=
      eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv U 0).symm)
    let jIso : HomotopyCategory.mk t ≅ HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌) cV) :=
      eqToIso (congrArg HomotopyCategory.mk (by
        rw [evalAtDegree_app_functionSpaceVertexEquiv, SimplicialObjectIn.yonedaEquiv_degree,
          const_app_zero]))
    have hTargetTerm : Limits.IsTerminal (HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌) cV)) :=
      htTerm.ofIso jIso
    have hHom := areHomotopic_of_commSq (f := f) (g := α.map (evalAtDegree X 0))
      iIso jIso (hTargetTerm.hom_ext _ _)
    exact ⟨cV, α, hα, (isEffectiveEpimorphism_iff_of_areHomotopic hHom).1 hf⟩

/-- Every hypercovering `U` satisfies that `U₀ ⟶ t` is an effective epimorphism for any final
object `t` of `X`. -/
theorem IsHypercovering.isEffectiveEpimorphism_to_isFinal {X : SSet.{u}} [X.Quasicategory]
    {U : SimplicialObjectIn X} (hU : IsHypercovering U) {t : X _⦋0⦌} (ht : IsFinal X t)
    (f : Edge (SSet.yonedaEquiv (U.degree 0)) t) :
    IsEffectiveEpimorphism f :=
  (isHypercovering_degree_zero_iff U ht f).1 (hU 0)

/-! #### Section 4B: Degree `1` (`cosk_0 U` and `(d₁, d₀) : U₁ ⟶ U₀ × U₀`) -/

private abbrev PointCat' := ULift.{u} (Fin (0 + 1))

private def zeroCommaFunctor (m : ℕ) :
    Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1)))) ⥤ (AsSmall.{u} SimplexCategory)ᵒᵖ where
  obj
    | Join.left _ => op (AsSmall.up.obj ⦋m⦌)
    | Join.right _ => op (AsSmall.up.obj ⦋0⦌)
  map {x y} f := by
    cases x with
    | left _ =>
      cases y with
      | left _ => exact 𝟙 _
      | right j => exact (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j.as.down)).op
    | right _ =>
      cases y with
      | left _ => exact (f : PEmpty).elim
      | right _ => exact 𝟙 _
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · exact (Category.id_comp _).symm
    · exact (Category.id_comp _).symm
    · exact (g : PEmpty).elim
    · have h := Discrete.ext (Discrete.eq_of_hom g.down)
      subst h
      exact (Category.comp_id _).symm
    · exact (f : PEmpty).elim
    · exact (f : PEmpty).elim
    · exact (g : PEmpty).elim
    · exact (Category.id_comp _).symm

/-- The canonical cone index `Δ⁰ ⋆ N(Discrete (Fin (m + 1))) ⟶ N(Δ)ᵒᵖ` sending the apex to `[m]`
and the `j`-th vertex of the base to `[0]` along the vertex inclusion `{j} ↪ [m]`. -/
def zeroProductConeIndex (m : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ⟶
      (simplexCategoryNerve.{u}).op :=
  simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ
      𝟙 (nerve (Discrete (ULift.{u} (Fin (m + 1)))))) ≫
    (LeanFormalizations.Quasicategories.nerveJoinIso PointCat'.{u}
      (Discrete (ULift.{u} (Fin (m + 1))))).inv ≫
    nerveMap (zeroCommaFunctor.{u} m) ≫
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom

/-- The canonical product cone for a simplicial object `V` at degree `m`, with apex `V_m` and
`m + 1` legs `V_m ⟶ V_0` induced by the vertex inclusions `[0] ⟶ [m]`. -/
def simplicialProductCone {X : SSet.{u}} (V : SimplicialObjectIn X) (m : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ⟶ X :=
  zeroProductConeIndex.{u} m ≫ V

private theorem pointNerveIso_hom_eq' :
    (stdSimplex.isoNerve.{u} 0).hom =
      SSet.const (nerveVertex (ULift.up (0 : Fin (0 + 1)) : PointCat'.{u})) := by
  apply (cancel_mono (stdSimplex.isoNerve.{u} 0).inv).1
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinInl_map_nerveJoinIso_inv {A B : SSet.{u}} {C D : Type u}
    [Category.{u} C] [Category.{u} D] (f : A ⟶ nerve C) (g : B ⟶ nerve D) :
    simplicialJoinInl A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv =
      f ≫ nerveMap (Join.inclLeft C D) := by
  have h1 : simplicialJoinInl A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      f ≫ simplicialJoinInl (nerve C) (nerve D) := simplicialJoinInl_naturality f g
  have h2 : simplicialJoinInl (nerve C) (nerve D) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv =
      nerveMap (Join.inclLeft C D) := LeanFormalizations.Quasicategories.nerveJoinIso_inl C D
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (f ≫ ·) h2)))

set_option backward.isDefEq.respectTransparency false in
private theorem simplicialJoinInr_map_nerveJoinIso_inv {A B : SSet.{u}} {C D : Type u}
    [Category.{u} C] [Category.{u} D] (f : A ⟶ nerve C) (g : B ⟶ nerve D) :
    simplicialJoinInr A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv =
      g ≫ nerveMap (Join.inclRight C D) := by
  have h1 : simplicialJoinInr A B ≫ simplicialJoinBifunctor.map (f ×ₘ g) =
      g ≫ simplicialJoinInr (nerve C) (nerve D) := simplicialJoinInr_naturality f g
  have h2 : simplicialJoinInr (nerve C) (nerve D) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv =
      nerveMap (Join.inclRight C D) := LeanFormalizations.Quasicategories.nerveJoinIso_inr C D
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (LeanFormalizations.Quasicategories.nerveJoinIso C D).inv) h1).trans
      ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h2)))

set_option backward.isDefEq.respectTransparency false in
private theorem zeroProductConeIndex_inl (m : ℕ) :
    simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
      zeroProductConeIndex.{u} m = SSet.yonedaEquiv.symm (simplexVertex.{u} m) := by
  have hStep : simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
      zeroProductConeIndex.{u} m =
      (simplicialJoinInl (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ
          𝟙 (nerve (Discrete (ULift.{u} (Fin (m + 1)))))) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso PointCat'.{u}
          (Discrete (ULift.{u} (Fin (m + 1))))).inv) ≫
      nerveMap (zeroCommaFunctor.{u} m) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
    dsimp only [zeroProductConeIndex]; simp only [Category.assoc]
  rw [hStep, simplicialJoinInl_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom
      (𝟙 (nerve (Discrete (ULift.{u} (Fin (m + 1)))))),
    pointNerveIso_hom_eq']
  let sv : ((nerve (AsSmall.{u} SimplexCategory)).op) _⦋0⦌ := simplexVertex.{u} m
  change _ = SSet.yonedaEquiv.symm sv
  apply (SSet.yonedaEquiv (X := (nerve (AsSmall.{u} SimplexCategory)).op)).injective
  rw [Equiv.apply_symm_apply, SSet.const_comp, ← Category.assoc,
    SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const]
  apply (SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory))).injective
  have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} m) =
      nerveVertex (AsSmall.up.obj ⦋m⦌) := Equiv.apply_symm_apply _ _
  change SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) _ =
    SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} m)
  rw [hs]
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

set_option backward.isDefEq.respectTransparency false in
private theorem zeroProductConeIndex_inr_app_zero (m : ℕ)
    (x : (nerve (Discrete (ULift.{u} (Fin (m + 1))))) _⦋0⦌) :
    (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
      zeroProductConeIndex.{u} m).app (op ⦋0⦌) x = simplexVertex.{u} 0 := by
  have hStep : simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
      zeroProductConeIndex.{u} m =
      (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ
          𝟙 (nerve (Discrete (ULift.{u} (Fin (m + 1)))))) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso PointCat'.{u}
          (Discrete (ULift.{u} (Fin (m + 1))))).inv) ≫
      nerveMap (zeroCommaFunctor.{u} m) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
    dsimp only [zeroProductConeIndex]; simp only [Category.assoc]
  rw [hStep, simplicialJoinInr_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom
      (𝟙 (nerve (Discrete (ULift.{u} (Fin (m + 1)))))),
    Category.id_comp]
  apply (SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory))).injective
  have hs : SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} 0) =
      nerveVertex (AsSmall.up.obj ⦋0⦌) := Equiv.apply_symm_apply _ _
  change SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) _ =
    SSet.opObjEquiv (X := nerve (AsSmall.{u} SimplexCategory)) (simplexVertex.{u} 0)
  rw [hs]
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

set_option backward.isDefEq.respectTransparency false in
private theorem zeroProductConeIndex_inr_range_le (m : ℕ) :
    Subcomplex.range
        (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
          zeroProductConeIndex.{u} m) ≤
      fullSubcategory (simplexCategoryNerve.{u}).op (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) := by
  apply range_le_fullSubcategory_of_vertices
  intro x
  rw [zeroProductConeIndex_inr_app_zero]
  change SimplicialCoskeleton.diagramDegreeAtMost.{u} 0
    (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))))
  rw [SimplicialCoskeleton.diagramDegreeAtMost, PointwiseKanExtension.oppositeObjectProperty_mk]
  change ((0 : ℕ) : WithBot ℕ) ≤ (0 : WithBot ℕ)
  exact le_rfl

set_option backward.isDefEq.respectTransparency false in
private def zeroCommaLinkHom (m : ℕ) :
    nerve (Discrete (ULift.{u} (Fin (m + 1)))) ⟶
      PointwiseKanExtension.relativeCoLink (SimplicialCoskeleton.inclusion.{u} 0)
        (SSet.yonedaEquiv.symm (simplexVertex.{u} m)) :=
  pullback.lift
    ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (simplexVertex.{u} m)) _).symm
      ⟨zeroProductConeIndex.{u} m, zeroProductConeIndex_inl m⟩)
    ((fullSubcategory (simplexCategoryNerve.{u}).op (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0)).lift
      (simplicialJoinInr _ _ ≫ zeroProductConeIndex.{u} m)
      (zeroProductConeIndex_inr_range_le m))
    (by
      rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
      exact (Subcomplex.lift_ι _ _).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem zeroCommaLinkHom_evaluation (m : ℕ) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ zeroCommaLinkHom.{u} m) ≫
      PointwiseKanExtension.coLinkEvaluation (SimplicialCoskeleton.inclusion.{u} 0)
        (SSet.yonedaEquiv.symm (simplexVertex.{u} m)) =
      zeroProductConeIndex.{u} m := by
  unfold PointwiseKanExtension.coLinkEvaluation
  rw [← simplicialUndercategoryHomEquiv_naturality]
  change (simplicialUndercategoryHomEquiv _ _ (zeroCommaLinkHom.{u} m ≫ pullback.fst _ _)).val = _
  rw [zeroCommaLinkHom, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem eqToIso_stdSimplex_map {a b : ℕ} (h : a = b) (i : Fin (a + 1)) :
    stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋a⦌ i) ≫
        (eqToIso (congrArg (fun n ↦ (Δ[n] : SSet.{u})) h)).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋b⦌ (i.cast (congrArg (· + 1) h))) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_zeroCommaLinkHom (m : ℕ) : IsIso (zeroCommaLinkHom.{u} m) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro ⟨⟨k⟩⟩
  rw [isIso_iff_bijective]
  let p := SSet.yonedaEquiv.symm (simplexVertex.{u} m)
  let i0 := SimplicialCoskeleton.inclusion.{u} 0
  let L := PointwiseKanExtension.relativeCoLink i0 p
  have h0k : 0 + k + 1 = k + 1 := Nat.succ_inj.2 (Nat.zero_add k)
  let jIso : simplicialJoin (Δ[0] : SSet.{u}) Δ[k] ≅ Δ[k + 1] :=
    simplicialJoinStdIso 0 k ≪≫ eqToIso (congrArg (fun n ↦ (Δ[n] : SSet.{u})) h0k)
  have hjIso_inl : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫ jIso.inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[k] := by
    rw [Iso.comp_inv_eq]
    dsimp only [jIso]
    rw [Iso.trans_hom, ← Category.assoc, simplicialJoinStdIso_inl]
    have h2 := eqToIso_stdSimplex_map.{u} h0k 0
    refine ((congrArg (· ≫ (eqToIso (congrArg (fun n ↦ (Δ[n] : SSet.{u})) h0k)).hom) ?_).trans h2).symm
    congr 1; apply SimplexCategory.Hom.ext; ext i; fin_cases i
    change ((AugmentedSimplexCategory.inl' ⦋0⦌ ⦋k⦌).toOrderHom 0 : ℕ) = 0
    rw [AugmentedSimplexCategory.inl'_eval]
    rfl
  have hjIso_inr (i : Fin (k + 1)) : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) ≫ jIso.inv =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫ simplicialJoinInr (Δ[0] : SSet.{u}) Δ[k] := by
    rw [Iso.comp_inv_eq]
    dsimp only [jIso]
    rw [Iso.trans_hom, Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinStdIso_inr,
      ← Category.assoc, ← stdSimplex.map_comp]
    have h2 := eqToIso_stdSimplex_map.{u} h0k (i.succ.cast (congrArg (· + 1) h0k.symm))
    have hcast : (i.succ.cast (congrArg (· + 1) h0k.symm)).cast (congrArg (· + 1) h0k) = i.succ := by
      ext; rfl
    rw [hcast] at h2
    refine ((congrArg (· ≫ (eqToIso (congrArg (fun n ↦ (Δ[n] : SSet.{u})) h0k)).hom) ?_).trans h2).symm
    congr 1
    apply SimplexCategory.Hom.ext; ext t; fin_cases t
    change ((AugmentedSimplexCategory.inr' ⦋0⦌ ⦋k⦌).toOrderHom i : ℕ) =
      ((i.succ.cast (congrArg (· + 1) h0k.symm) : Fin ((0 + k + 1) + 1)) : ℕ)
    rw [AugmentedSimplexCategory.inr'_eval]
    simp; omega
  let toChain (z : L _⦋k⦌) : ComposableArrows (AsSmall.{u} SimplexCategory)ᵒᵖ (k + 1) :=
    SSet.yonedaEquiv (jIso.inv ≫
      (simplicialUndercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val ≫
      (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)
  have hToChain_inj : Function.Injective toChain := by
    intro z₁ z₂ hz
    have h1 := (cancel_mono (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).1
      ((cancel_epi jIso.inv).1 (SSet.yonedaEquiv.injective hz))
    have h2 : (pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z₁ =
        (pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z₂ :=
      SSet.yonedaEquiv.symm.injective
        ((simplicialUndercategoryHomEquiv p Δ[k]).injective (Subtype.ext h1))
    have h3 : (SSet.yonedaEquiv.symm z₁ : (Δ[k] : SSet.{u}) ⟶ L) = SSet.yonedaEquiv.symm z₂ := by
      apply pullback.hom_ext
      · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, h2]
      · apply (cancel_mono i0).1
        rw [Category.assoc, Category.assoc, ← pullback.condition,
          ← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp, h2]
    exact SSet.yonedaEquiv.symm.injective h3
  have hThinJoin : ∀ (x y : Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))),
      Subsingleton (x ⟶ y) := by
    intro x y
    cases x with
    | left a =>
      cases y with
      | left b => exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
      | right _ => exact ⟨fun _ _ ↦ rfl⟩
    | right a =>
      cases y with
      | left _ => exact ⟨fun f _ ↦ (f : PEmpty).elim⟩
      | right b => exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
  let joinChain (c : (nerve (Discrete (ULift.{u} (Fin (m + 1))))) _⦋k⦌) :
      ComposableArrows (Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))) (k + 1) :=
    { obj := Fin.cases (Join.left ⟨0⟩) (fun i ↦ Join.right (c.obj i))
      map := fun {a b} hab ↦ by
        revert hab
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · intro _; exact 𝟙 _
          · intro _ _; exact PUnit.unit
        · intro i
          refine Fin.cases ?_ ?_ b
          · intro hab; exact (Fin.not_lt_zero _ (Fin.lt_of_lt_of_le (Fin.succ_pos i) (leOfHom hab))).elim
          · intro i' hab
            exact (Join.inclRight PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))).map
              (c.map (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom hab))))
      map_id := fun a ↦ (hThinJoin _ _).elim _ _
      map_comp := fun _ _ ↦ (hThinJoin _ _).elim _ _ }
  have hToChain_eq (c : (nerve (Discrete (ULift.{u} (Fin (m + 1))))) _⦋k⦌) :
      toChain ((zeroCommaLinkHom.{u} m).app (op ⦋k⦌) c) =
        joinChain c ⋙ zeroCommaFunctor.{u} m := by
    have hEval : (simplicialUndercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌)
          ((zeroCommaLinkHom.{u} m).app (op ⦋k⦌) c)))).val =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.yonedaEquiv.symm c) ≫
          zeroProductConeIndex.{u} m := by
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc]
      have hf : zeroCommaLinkHom.{u} m ≫ pullback.fst (simplicialUndercategoryProjection p) i0 =
          (simplicialUndercategoryHomEquiv p _).symm ⟨zeroProductConeIndex.{u} m, zeroProductConeIndex_inl m⟩ :=
        pullback.lift_fst _ _ _
      rw [hf, simplicialUndercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
    let Fc : (Δ[k + 1] : SSet.{u}) ⟶
        nerve (Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))) :=
      jIso.inv ≫
        simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ SSet.yonedaEquiv.symm c) ≫
        (LeanFormalizations.Quasicategories.nerveJoinIso PointCat'.{u} _).inv
    have hChain : toChain ((zeroCommaLinkHom.{u} m).app (op ⦋k⦌) c) =
        SSet.yonedaEquiv (Fc ≫ nerveMap (zeroCommaFunctor.{u} m)) := by
      dsimp only [toChain, Fc]
      rw [hEval, zeroProductConeIndex]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
      rfl
    have hFc_obj (t : Fin (k + 2)) : (SSet.yonedaEquiv Fc).obj t = (joinChain c).obj t := by
      refine Fin.cases ?_ ?_ t
      · have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) Fc
        have h1 : (SSet.yonedaEquiv Fc).obj 0 =
            (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫ Fc)).obj 0 :=
          congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
        rw [h1]
        dsimp only [Fc]
        rw [← Category.assoc, hjIso_inl,
          simplicialJoinInl_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom (SSet.yonedaEquiv.symm c),
          pointNerveIso_hom_eq', SSet.const_comp, SSet.yonedaEquiv_const]
        rfl
      · intro i
        have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) Fc
        have h1 : (SSet.yonedaEquiv Fc).obj i.succ =
            (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) ≫ Fc)).obj 0 :=
          congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
        rw [h1]
        dsimp only [Fc]
        rw [← Category.assoc, hjIso_inr i, Category.assoc,
          simplicialJoinInr_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom (SSet.yonedaEquiv.symm c),
          ← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
          Equiv.apply_symm_apply]
        rfl
    have hFc_eq : SSet.yonedaEquiv Fc = joinChain c :=
      Functor.ext_of_iso (NatIso.ofComponents (fun t ↦ eqToIso (hFc_obj t))
        (fun _ ↦ (hThinJoin _ _).elim _ _)) hFc_obj
    rw [hChain, SSet.yonedaEquiv_comp, hFc_eq]
    rfl
  constructor
  · intro c₁ c₂ hc
    have hEq : joinChain c₁ ⋙ zeroCommaFunctor.{u} m = joinChain c₂ ⋙ zeroCommaFunctor.{u} m := by
      rw [← hToChain_eq c₁, ← hToChain_eq c₂, hc]
    have hmap := Functor.congr_hom hEq (homOfLE (Fin.zero_le (1 : Fin (k + 2))))
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hmap
    have h1 : SimplexCategory.const ⦋0⦌ ⦋m⦌ (c₁.obj 0).as.down =
        SimplexCategory.const ⦋0⦌ ⦋m⦌ (c₂.obj 0).as.down :=
      congrArg (fun f ↦ f.unop.down) hmap
    have hj : (c₁.obj 0).as.down = (c₂.obj 0).as.down :=
      congrArg (fun φ : ⦋0⦌ ⟶ ⦋m⦌ ↦ φ.toOrderHom 0) h1
    have hobj (i : Fin (k + 1)) : c₁.obj i = c₂.obj i := by
      have hi1 : c₁.obj 0 = c₁.obj i := Discrete.ext (Discrete.eq_of_hom (c₁.map (homOfLE (Fin.zero_le i))))
      have hi2 : c₂.obj 0 = c₂.obj i := Discrete.ext (Discrete.eq_of_hom (c₂.map (homOfLE (Fin.zero_le i))))
      rw [← hi1, ← hi2]
      exact Discrete.ext (ULift.ext hj)
    exact Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hobj i))
      (fun _ ↦ Subsingleton.elim _ _)) hobj
  · intro z
    let ch := toChain z
    have h0 : ch.obj 0 = op (AsSmall.up.obj ⦋m⦌) := by
      have hfac := (simplicialUndercategoryHomEquiv p Δ[k]
        (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).property
      have hfac' : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
          jIso.inv ≫
          (simplicialUndercategoryHomEquiv p Δ[k]
            (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val = p := by
        rw [← Category.assoc, hjIso_inl]
        exact hfac
      have hval := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ (simplexCategoryNerve.{u}).op ↦
          ((SSet.yonedaEquiv (g ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0)) hfac'
      have hlhs : ch.obj 0 = (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0) ≫
          jIso.inv ≫
          (simplicialUndercategoryHomEquiv p Δ[k]
            (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val ≫
          (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0 := by
        dsimp only [ch, toChain]
        have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ 0)
          (jIso.inv ≫
            (simplicialUndercategoryHomEquiv p Δ[k]
              (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val ≫
            (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)
        exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hn
      rw [hlhs, Category.assoc, Category.assoc] at *
      have hsimp : (SSet.yonedaEquiv (p ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0 =
          op (AsSmall.up.obj ⦋m⦌) := by
        apply Opposite.unop_injective
        change ((SSet.yonedaEquiv (p ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0).unop =
          AsSmall.up.obj ⦋m⦌
        have hinv := nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) (nerveVertex (AsSmall.up.obj ⦋m⦌))
        have hp : SSet.yonedaEquiv (p ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv) =
            reverseNerveChain (AsSmall.{u} SimplexCategory) (nerveVertex (AsSmall.up.obj ⦋m⦌)) := by
          rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact hinv
        exact congrArg (fun c : ComposableArrows (AsSmall.{u} SimplexCategory)ᵒᵖ 0 ↦ (c.obj 0).unop) hp
      exact hval.trans hsimp
    have hsucc (i : Fin (k + 1)) : ch.obj i.succ = op (AsSmall.up.obj ⦋0⦌) := by
      have hmem := ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z).property
        (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)
      have hcond : (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[k] ≫
          (simplicialUndercategoryHomEquiv p Δ[k]
            (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val) =
          SSet.yonedaEquiv.symm ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z) ≫ i0 := by
        rw [← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_symm_comp,
          SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
          (ConcreteCategory.congr_hom
            (NatTrans.congr_app (pullback.condition (f := simplicialUndercategoryProjection p) (g := i0))
              (op ⦋k⦌)) z)
      have hdeg : ((AsSmall.down.obj (ch.obj i.succ).unop).len : WithBot ℕ) ≤ (0 : WithBot ℕ) := by
        have hch : ch.obj i.succ =
            (SSet.yonedaEquiv ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
              SSet.yonedaEquiv.symm ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z) ≫ i0) ≫
              (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0 := by
          dsimp only [ch, toChain]
          let g : (Δ[k + 1] : SSet.{u}) ⟶ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
            jIso.inv ≫
              (simplicialUndercategoryHomEquiv p Δ[k]
                (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val ≫
              (nerveOpIso (AsSmall.{u} SimplexCategory)).inv
          have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) g
          have h1 := congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hn
          have hMorph : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) ≫ g =
              (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
                SSet.yonedaEquiv.symm ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z) ≫ i0) ≫
                (nerveOpIso (AsSmall.{u} SimplexCategory)).inv := by
            let u : simplicialJoin (Δ[0] : SSet.{u}) Δ[k] ⟶ (simplexCategoryNerve.{u}).op :=
              (simplicialUndercategoryHomEquiv p Δ[k]
                (SSet.yonedaEquiv.symm ((pullback.fst (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z))).val
            let invIso : (simplexCategoryNerve.{u}).op ⟶ nerve (AsSmall.{u} SimplexCategory)ᵒᵖ :=
              (nerveOpIso (AsSmall.{u} SimplexCategory)).inv
            change stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k + 1⦌ i.succ) ≫
                jIso.inv ≫ u ≫ invIso = _ ≫ invIso
            rw [← Category.assoc (stdSimplex.map _), hjIso_inr i, Category.assoc, Category.assoc,
              ← Category.assoc (simplicialJoinInr _ _), hcond]
          rw [hMorph] at h1
          exact h1
        rw [hch]
        have heq : (SSet.yonedaEquiv ((stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
            SSet.yonedaEquiv.symm ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z) ≫ i0) ≫
            (nerveOpIso (AsSmall.{u} SimplexCategory)).inv)).obj 0 =
            op ((SSet.opObjEquiv (((simplexCategoryNerve.{u}).op).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
              ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z).val)).obj 0) := by
          rw [SSet.yonedaEquiv_comp]
          have hv : SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i) ≫
              SSet.yonedaEquiv.symm ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z) ≫ i0) =
              ((simplexCategoryNerve.{u}).op).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
                ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z).val := by
            rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality,
              Equiv.apply_symm_apply]
            rfl
          rw [hv]
          let w := ((simplexCategoryNerve.{u}).op).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
            ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z).val
          have hw : SSet.opObjEquiv.symm (SSet.opObjEquiv w) = w := Equiv.symm_apply_apply _ _
          have hinv := nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) (SSet.opObjEquiv w)
          change ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) w).obj 0 = _
          rw [← hw]
          exact congrArg (fun c : ComposableArrows _ 0 ↦ c.obj 0) hinv
        rw [heq]
        let y := ((simplexCategoryNerve.{u}).op).map (SimplexCategory.const ⦋0⦌ ⦋k⦌ i).op
          ((pullback.snd (simplicialUndercategoryProjection p) i0).app (op ⦋k⦌) z).val
        have hy : y = SSet.opObjEquiv.symm (SSet.opObjEquiv y) := (Equiv.symm_apply_apply _ _).symm
        change SimplicialCoskeleton.diagramDegreeAtMost.{u} 0 (HomotopyCategory.mk y) at hmem
        rw [SimplicialCoskeleton.diagramDegreeAtMost, hy, PointwiseKanExtension.oppositeObjectProperty_mk] at hmem
        exact hmem
      have hlen : (AsSmall.down.obj (ch.obj i.succ).unop).len = 0 := by
        have hle : (AsSmall.down.obj (ch.obj i.succ).unop).len ≤ 0 := WithBot.coe_le_coe.1 hdeg
        omega
      apply Opposite.unop_injective
      change (ch.obj i.succ).unop = AsSmall.up.obj ⦋0⦌
      cases hobj : (ch.obj i.succ).unop with
      | up s =>
        cases s with
        | mk len =>
          have : len = 0 := by simpa [hobj] using hlen
          subst this
          rfl
    let φ : ⦋0⦌ ⟶ ⦋m⦌ :=
      AsSmall.down.map (eqToHom h0.symm ≫ ch.map (homOfLE (Fin.zero_le (1 : Fin (k + 2)))) ≫
        eqToHom (hsucc 0)).unop
    let j : Fin (m + 1) := φ.toOrderHom 0
    let c : (nerve (Discrete (ULift.{u} (Fin (m + 1))))) _⦋k⦌ :=
      (Functor.const _).obj ⟨⟨j⟩⟩
    refine ⟨c, hToChain_inj ?_⟩
    rw [hToChain_eq c]
    have hObjEq (t : Fin (k + 2)) :
        (joinChain c ⋙ zeroCommaFunctor.{u} m).obj t = ch.obj t := by
      refine Fin.cases ?_ ?_ t
      · rw [h0]; rfl
      · intro i; rw [hsucc i]; rfl
    have hSub00 : Subsingleton ((op (AsSmall.up.obj ⦋0⦌) : (AsSmall.{u} SimplexCategory)ᵒᵖ) ⟶
        op (AsSmall.up.obj ⦋0⦌)) := by
      constructor; intro a b; apply Quiver.Hom.unop_inj; apply ULift.ext
      exact SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    refine Functor.ext_of_iso (NatIso.ofComponents (fun t ↦ eqToIso (hObjEq t)) ?_) hObjEq
    intro a b hab
    revert hab
    refine Fin.cases ?_ ?_ a
    · refine Fin.cases ?_ ?_ b
      · intro hab
        have : hab = 𝟙 0 := Subsingleton.elim _ _
        subst this; simp
      · intro i hab
        have hhab : hab = homOfLE (Fin.zero_le i.succ) := Subsingleton.elim _ _
        subst hhab
        have hstep : ch.map (homOfLE (Fin.zero_le i.succ)) =
            ch.map (homOfLE (Fin.zero_le (1 : Fin (k + 2)))) ≫
              ch.map (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i))) := by
          rw [← ch.map_comp]
          exact congrArg ch.map (Subsingleton.elim _ _)
        have htriv : ch.map (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i))) =
            eqToHom (hsucc 0) ≫ eqToHom (hsucc i).symm := by
          have := hSub00
          have h1 : eqToHom (hsucc 0).symm ≫ ch.map (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i))) ≫
              eqToHom (hsucc i) = 𝟙 _ := Subsingleton.elim _ _
          calc
            ch.map (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i)))
              = eqToHom (hsucc 0) ≫ (eqToHom (hsucc 0).symm ≫
                  ch.map (homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le i))) ≫
                  eqToHom (hsucc i)) ≫ eqToHom (hsucc i).symm := by simp [Category.assoc]
            _ = eqToHom (hsucc 0) ≫ 𝟙 _ ≫ eqToHom (hsucc i).symm := by rw [h1]
            _ = _ := by simp
        have hmap1 : (joinChain c ⋙ zeroCommaFunctor.{u} m).map (homOfLE (Fin.zero_le i.succ)) =
            eqToHom h0.symm ≫ ch.map (homOfLE (Fin.zero_le (1 : Fin (k + 2)))) ≫
              eqToHom (hsucc 0) := by
          apply Quiver.Hom.unop_inj
          apply ULift.ext
          change SimplexCategory.const ⦋0⦌ ⦋m⦌ j = φ
          apply SimplexCategory.Hom.ext; ext t; fin_cases t; rfl
        simp only [eqToIso.hom]
        rw [hmap1, hstep, htriv]
        simp only [Category.assoc]
    · intro i
      refine Fin.cases ?_ ?_ b
      · intro hab
        exfalso; exact Fin.not_lt_zero _ (Fin.lt_of_lt_of_le (Fin.succ_pos i) (leOfHom hab))
      · intro i' _
        have hsub : Subsingleton ((joinChain c ⋙ zeroCommaFunctor.{u} m).obj i.succ ⟶
            ch.obj i'.succ) := by
          change Subsingleton (op (AsSmall.up.obj ⦋0⦌) ⟶ ch.obj i'.succ)
          rw [hsucc i']; exact hSub00
        exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_restrict_iff_of_isIso {K K' X : SSet.{u}} [X.Quasicategory]
    (e : K ⟶ K') [IsIso e] (q : simplicialLeftCone K' ⟶ X) :
    IsLimitDiagram q ↔
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e) ≫ q) := by
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : IsIso (SSet.opFunctor.map e) := inferInstance
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q,
    isLimitDiagram_iff_isColimitDiagram_opposite (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e) ≫ q)]
  have hOp : oppositeLimitConeDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e) ≫ q) =
      simplicialJoinBifunctor.map (SSet.opFunctor.map e ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
        oppositeLimitConeDiagram q := by
    have h : (simplicialLeftConeOpIso K).inv ≫
          SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e)) =
        simplicialJoinBifunctor.map (SSet.opFunctor.map e ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialLeftConeOpIso K').inv := by
      apply (cancel_mono (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K').hom).1
      have hNat := LeanFormalizations.Quasicategories.simplicialJoinOpIso_naturality (𝟙 (Δ[0] : SSet.{u})) e
      rw [SSet.opFunctor.map_id] at hNat
      change SSet.opFunctor.map (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e)) ≫
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K').hom =
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (Δ[0] : SSet.{u}) K).hom ≫
        simplicialJoinBifunctor.map (SSet.opFunctor.map e ×ₘ 𝟙 ((Δ[0] : SSet.{u}).op)) at hNat
      dsimp only [simplicialLeftConeOpIso]
      rw [Iso.trans_inv, Iso.trans_inv, Functor.mapIso_inv, Functor.mapIso_inv, Category.assoc,
        Category.assoc, Category.assoc, Category.assoc, hNat, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
    simp only [oppositeLimitConeDiagram, Functor.map_comp, ← Category.assoc, h]
  rw [hOp]
  exact isColimitDiagram_restrict_iff (isCofinal_of_isIso (SSet.opFunctor.map e)) _

/-- **HTT Remark 6.5.3.3 (degree `1`, `0`-coskeletal characterization).** A simplicial object `V` is
`0`-coskeletal (`IsPointwiseRightKan (diagramDegreeAtMost 0) V`) if and only if for every `m : ℕ`,
the canonical cone `simplicialProductCone V m` is a product diagram exhibiting `V_m ≃ V_0^{m + 1}`. -/
theorem isPointwiseRightKan_zero_iff {X : SSet.{u}} [X.Quasicategory]
    (V : SimplicialObjectIn X) :
    IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) V ↔
      ∀ m : ℕ, IsProductDiagram (simplicialProductCone V m) := by
  have hCone (m : ℕ) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ zeroCommaLinkHom.{u} m) ≫
        PointwiseKanExtension.inducedRightCommaCone (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0)
          V (simplexVertex.{u} m) = simplicialProductCone V m := by
    rw [PointwiseKanExtension.inducedRightCommaCone, ← Category.assoc, zeroCommaLinkHom_evaluation,
      simplicialProductCone]
  have hIff (m : ℕ) :
      IsLimitDiagram (PointwiseKanExtension.inducedRightCommaCone
        (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) V (simplexVertex.{u} m)) ↔
        IsProductDiagram (simplicialProductCone V m) := by
    let : IsIso (zeroCommaLinkHom.{u} m) := isIso_zeroCommaLinkHom m
    rw [← hCone m, IsProductDiagram]
    exact isLimitDiagram_restrict_iff_of_isIso (zeroCommaLinkHom.{u} m) _
  constructor
  · intro hV m
    exact (hIff m).1 (hV (simplexVertex.{u} m))
  · intro hV x
    obtain ⟨m, rfl⟩ := exists_eq_simplexVertex x
    exact (hIff m).2 (hV m)

/-- The apex of `simplicialProductCone V m` is `V_m`. -/
theorem limitConeApex_simplicialProductCone {X : SSet.{u}} (V : SimplicialObjectIn X) (m : ℕ) :
    limitConeApex (simplicialProductCone V m) = SSet.yonedaEquiv (V.degree m) := by
  rw [limitConeApex, simplicialProductCone, ← Category.assoc, zeroProductConeIndex_inl,
    SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- Every base vertex of `simplicialProductCone V m` is `V_0`. -/
theorem simplicialProductCone_base_vertex {X : SSet.{u}} (V : SimplicialObjectIn X) (m : ℕ)
    (j : Fin (m + 1)) :
    (simplicialJoinInr (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin (m + 1))))) ≫
      simplicialProductCone V m).app (op ⦋0⦌) (discreteVertex (ULift.up j)) =
      SSet.yonedaEquiv (V.degree 0) := by
  rw [simplicialProductCone, ← Category.assoc]
  change V.app (op ⦋0⦌) ((simplicialJoinInr _ _ ≫ zeroProductConeIndex.{u} m).app (op ⦋0⦌)
    (discreteVertex (ULift.up j))) = _
  rw [zeroProductConeIndex_inr_app_zero, SimplicialObjectIn.yonedaEquiv_degree]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem zeroProductConeIndex_leg (m : ℕ) (j : Fin (m + 1)) :
    (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (discreteVertex (ULift.up j))) ≫
        zeroProductConeIndex.{u} m =
      SSet.yonedaEquiv.symm (simplexFaceEdge.{u} (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).edge := by
  let Fc : (Δ[1] : SSet.{u}) ⟶
      nerve (Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))) :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((stdSimplex.isoNerve.{u} 0).hom ×ₘ SSet.const (discreteVertex (ULift.up j))) ≫
      (LeanFormalizations.Quasicategories.nerveJoinIso PointCat'.{u} _).inv
  have hLHS : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.const (discreteVertex (ULift.up j))) ≫
      zeroProductConeIndex.{u} m =
      Fc ≫ nerveMap (zeroCommaFunctor.{u} m) ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).hom := by
    dsimp only [Fc, zeroProductConeIndex]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Functor.map_comp]
    rfl
  rw [hLHS]
  have hδ1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
    congr 1; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hδ0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    congr 1; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  let targetHom : (Join.left (ULift.up (0 : Fin (0 + 1))) :
      Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))) ⟶
      Join.right (Discrete.mk (ULift.up j)) := PUnit.unit
  have hObj (t : Fin 2) : (SSet.yonedaEquiv Fc).obj t =
      (ComposableArrows.mk₁ targetHom).obj t := by
    fin_cases t
    · dsimp only
      have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) Fc
      have h1 : (SSet.yonedaEquiv Fc).obj 0 =
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ Fc)).obj 0 :=
        congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
      change (SSet.yonedaEquiv Fc).obj 0 = (ComposableArrows.mk₁ targetHom).obj 0
      rw [h1]
      dsimp only [Fc]
      rw [← Category.assoc, hδ1,
        simplicialJoinInl_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom _,
        pointNerveIso_hom_eq', SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    · dsimp only
      have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) Fc
      have h1 : (SSet.yonedaEquiv Fc).obj 1 =
          (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ Fc)).obj 0 :=
        congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
      change (SSet.yonedaEquiv Fc).obj 1 = (ComposableArrows.mk₁ targetHom).obj 1
      rw [h1]
      dsimp only [Fc]
      rw [← Category.assoc, hδ0,
        simplicialJoinInr_map_nerveJoinIso_inv (stdSimplex.isoNerve.{u} 0).hom _,
        SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
  have hThin : ∀ (x y : Join PointCat'.{u} (Discrete (ULift.{u} (Fin (m + 1))))),
      Subsingleton (x ⟶ y) := by
    intro x y
    cases x with
    | left a =>
      cases y with
      | left b => exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
      | right _ => exact ⟨fun _ _ ↦ rfl⟩
    | right a =>
      cases y with
      | left _ => exact ⟨fun f _ ↦ (f : PEmpty).elim⟩
      | right b => exact ⟨fun f g ↦ ULift.ext (Subsingleton.elim f.down g.down)⟩
  have hFc : SSet.yonedaEquiv Fc = ComposableArrows.mk₁ targetHom :=
    Functor.ext_of_iso (NatIso.ofComponents (fun t ↦ eqToIso (hObj t))
      (fun _ ↦ (hThin _ _).elim _ _)) hObj
  apply (SSet.yonedaEquiv (X := (simplexCategoryNerve.{u}).op)).injective
  rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, hFc]
  change (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋1⦌)
      ((nerveMap (zeroCommaFunctor.{u} m)).app (op ⦋1⦌) (ComposableArrows.mk₁ targetHom)) =
    (nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).op)
  congr 1
  refine Functor.ext_of_iso (NatIso.ofComponents (fun t ↦ eqToIso (by fin_cases t <;> rfl)) ?_)
    (fun t ↦ by fin_cases t <;> rfl)
  intro a b hab
  fin_cases a <;> fin_cases b
  · rw [Subsingleton.elim hab (𝟙 _)]; simp
  · change (zeroCommaFunctor.{u} m).map targetHom ≫ 𝟙 _ =
      𝟙 _ ≫ (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).op
    rw [Category.id_comp, Category.comp_id]; rfl
  · exact absurd (leOfHom hab) (by decide)
  · rw [Subsingleton.elim hab (𝟙 _)]; simp

/-- The `j`-th leg of `simplicialProductCone V m` is the face edge `V.faceMap (const [0] [m] j)`. -/
theorem limitConeLeg_simplicialProductCone_edge {X : SSet.{u}} (V : SimplicialObjectIn X)
    (m : ℕ) (j : Fin (m + 1)) :
    (limitConeLeg (simplicialProductCone V m) (discreteVertex (ULift.up j))).edge =
      (V.faceMap (SimplexCategory.const ⦋0⦌ ⦋m⦌ j)).edge := by
  rw [limitConeLeg_edge, simplicialProductCone, ← Category.assoc, ← Category.assoc,
    Category.assoc (simplicialJoinStdIso 0 0).inv,
    zeroProductConeIndex_leg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 6.5.3.3 (degree `1`, `0`-coskeleton structure).** For any `0`-coskeleton unit
`α : U ⟶ V`, `V` satisfies `IsProductDiagram (simplicialProductCone V 1)` (exhibiting
`V₁ ≃ V₀ × V₀` with legs `d₁, d₀`) and `α₀ : U₀ ⟶ V₀` is an equivalence. -/
theorem isProductDiagram_and_isIso_degree_zero_of_isCoskeletonUnit_zero
    {X : SSet.{u}} [X.Quasicategory] {U V : SimplicialObjectIn X}
    {α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V)}
    (hα : IsCoskeletonUnit 0 α) :
    IsProductDiagram (simplicialProductCone V 1) ∧
      IsIso (homMk (SimplicialObjectIn.edgeAtDegree α 0)) := by
  have hV : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) V := by
    have h1 := hα.1
    rwa [Equiv.symm_apply_apply] at h1
  refine ⟨(isPointwiseRightKan_zero_iff V).1 hV 1, ?_⟩
  have hmem : simplexVertex.{u} 0 ∈
      (fullSubcategory (simplexCategoryNerve.{u}).op
        (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0)).obj (op ⦋0⦌) := by
    rw [mem_fullSubcategory_obj_zero]
    change SimplicialCoskeleton.diagramDegreeAtMost.{u} 0
      (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋0⦌))))
    rw [SimplicialCoskeleton.diagramDegreeAtMost, PointwiseKanExtension.oppositeObjectProperty_mk]
    change ((0 : ℕ) : WithBot ℕ) ≤ (0 : WithBot ℕ)
    exact le_rfl
  let pt0 : (SimplicialCoskeleton.truncatedIndex.{u} 0) _⦋0⦌ := ⟨simplexVertex.{u} 0, hmem⟩
  have hfac : evalAtDegree X 0 = SimplicialCoskeleton.restriction 0 X ≫ evalAtVertex pt0 X := by
    rw [← Category.id_comp (evalAtDegree X 0), evalAtDegree, comp_evalAtVertex, comp_evalAtVertex]
    have hun : uncurry (SimplicialCoskeleton.restriction 0 X) =
        SimplicialCoskeleton.inclusion 0 ▷ _ ≫ uncurry (𝟙 ((ihom (simplexCategoryNerve.{u}).op).obj X)) := by
      simp [SimplicialCoskeleton.restriction, uncurry_pre, uncurry_id_eq_ev]
    rw [hun, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  let : IsIso (homMk (α.map (SimplicialCoskeleton.restriction 0 X))) := hα.2
  have hIsoEv : IsIso (homMk (α.map (evalAtDegree X 0))) := by
    have heq : homMk (α.map (evalAtDegree X 0)) =
        (mapHomotopyCategory (evalAtVertex pt0 X)).map
          (homMk (α.map (SimplicialCoskeleton.restriction 0 X))) := by
      have hEdge : α.map (evalAtDegree X 0) =
          (α.map (SimplicialCoskeleton.restriction 0 X)).map (evalAtVertex pt0 X) := by
        ext
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hfac (op ⦋1⦌)) α.edge
      rw [hEdge]
      rfl
    rw [heq]
    infer_instance
  let iU : HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0)) :=
    eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv U 0))
  let iV : HomotopyCategory.mk ((evalAtDegree X 0).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (V.degree 0)) :=
    eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv V 0))
  have hHomEq : homMk (SimplicialObjectIn.edgeAtDegree α 0) =
      iU.inv ≫ homMk (α.map (evalAtDegree X 0)) ≫ iV.hom := by
    have hAux : ∀ {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b') (e : Edge a b),
        homMk (e.ofEq ha hb) =
          (eqToIso (congrArg HomotopyCategory.mk ha)).inv ≫ homMk e ≫
            (eqToIso (congrArg HomotopyCategory.mk hb)).hom := by
      intro a b a' b' ha hb e
      subst ha hb
      rw [show e.ofEq rfl rfl = e from Edge.ext rfl]
      simp
    exact hAux _ _ _
  rw [hHomEq]
  infer_instance

/-- **HTT Remark 6.5.3.3 (degree `1`, homotopy identification with `U₁ ⟶ U₀ × U₀`).**
Let `q : Δ⁰ ⋆ N(Discrete (ULift (Fin 2))) ⟶ X` be any binary product diagram of `(U₀, U₀)` and
`f : U₁ ⟶ limitConeApex q` any morphism whose compositions with the two projections in `hX` equal
`d₁ = U.face₁` and `d₀ = U.face₀`. Then for every `0`-coskeleton unit `α : U ⟶ v`, the degree-`1`
component `α₁ : U₁ ⟶ v₁` is homotopic to `f` in `Fun(Δ¹, X)`. -/
theorem areHomotopic_coskeletonUnit_zero_degree_one {X : SSet.{u}} [X.Quasicategory]
    (U : SimplicialObjectIn X)
    {v : (simplicialObjectCategory X) _⦋0⦌}
    {α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) v}
    (hα : IsCoskeletonUnit 0 α)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 2)))) ⟶ X}
    (hq : IsProductDiagram q)
    (hq0 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨0⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (hq1 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨1⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (f : Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex q))
    (hf0 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq0) = homMk U.face₁)
    (hf1 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq1) = homMk U.face₀) :
    AreHomotopic (SSet.yonedaEquiv.symm (α.map (evalAtDegree X 1)).edge)
      (SSet.yonedaEquiv.symm f.edge) := by
  obtain ⟨(V : SimplicialObjectIn X), rfl⟩ :=
    (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X).surjective v
  obtain ⟨hProdV, hIso0⟩ := isProductDiagram_and_isIso_degree_zero_of_isCoskeletonUnit_zero hα
  let e0 : HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 0)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (V.degree 0)) :=
    asIso (homMk (SimplicialObjectIn.edgeAtDegree α 0))
  have hEdgeEq : ∀ {a b a' b' : X _⦋0⦌} (ha : a = a') (hb : b = b')
      (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
      homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
        eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
    intro a b a' b' ha hb e₁ e₂ h
    subst ha hb
    rw [Edge.ext h]
    simp
  have hLegV (j : Fin 2) :
      homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex ⟨j⟩)) =
        eqToHom (congrArg HomotopyCategory.mk (limitConeApex_simplicialProductCone V 1)) ≫
          homMk (V.faceMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ j)) ≫
          eqToHom (congrArg HomotopyCategory.mk (simplicialProductCone_base_vertex V 1 j).symm) :=
    hEdgeEq (limitConeApex_simplicialProductCone V 1) (simplicialProductCone_base_vertex V 1 j)
      _ _ (limitConeLeg_simplicialProductCone_edge V 1 j)
  have hConst0 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ (1 : Fin 2) := by
    apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hConst1 : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ (0 : Fin 2) := by
    apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  have hLegV0 : homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex ⟨0⟩)) ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialProductCone_base_vertex V 1 0)) =
      eqToHom (congrArg HomotopyCategory.mk (limitConeApex_simplicialProductCone V 1)) ≫
        homMk V.face₁ := by
    rw [hLegV 0, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      hConst0]
  have hLegV1 : homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex ⟨1⟩)) ≫
      eqToHom (congrArg HomotopyCategory.mk (simplicialProductCone_base_vertex V 1 1)) =
      eqToHom (congrArg HomotopyCategory.mk (limitConeApex_simplicialProductCone V 1)) ≫
        homMk V.face₀ := by
    rw [hLegV 1, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
      hConst1]
  -- Base-index isomorphism `baseIso j : V₀(at j) ≅ q(j)` in `hX` built from `e0.inv`.
  let baseIso (a : ULift.{u} (Fin 2)) :
      HomotopyCategory.mk ((simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫
          simplicialProductCone V 1).app (op ⦋0⦌) (discreteVertex a)) ≅
        HomotopyCategory.mk ((simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫
          q).app (op ⦋0⦌) (discreteVertex a)) :=
    match a with
    | ⟨⟨0, _⟩⟩ =>
      eqToIso (congrArg HomotopyCategory.mk (simplicialProductCone_base_vertex V 1 0)) ≪≫
        e0.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hq0.symm)
    | ⟨⟨1, _⟩⟩ =>
      eqToIso (congrArg HomotopyCategory.mk (simplicialProductCone_base_vertex V 1 1)) ≪≫
        e0.symm ≪≫ eqToIso (congrArg HomotopyCategory.mk hq1.symm)
  obtain ⟨toQ, htoQ⟩ := hq.exists_comp_leg (w := limitConeApex (simplicialProductCone V 1))
    fun a ↦ homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex a)) ≫ (baseIso a).hom
  obtain ⟨toV, htoV⟩ := hProdV.exists_comp_leg (w := limitConeApex q)
    fun a ↦ homMk (limitConeLeg q (discreteVertex a)) ≫ (baseIso a).inv
  let apexIso : HomotopyCategory.mk (limitConeApex (simplicialProductCone V 1)) ≅
      HomotopyCategory.mk (limitConeApex q) :=
    { hom := toQ
      inv := toV
      hom_inv_id := hProdV.hom_ext fun a ↦ by
        rw [Category.assoc, htoV, ← Category.assoc, htoQ, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp]
      inv_hom_id := hq.hom_ext fun a ↦ by
        rw [Category.assoc, htoQ, ← Category.assoc, htoV, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp] }
  let jIso : HomotopyCategory.mk ((evalAtDegree X 1).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V)) ≅
      HomotopyCategory.mk (limitConeApex q) :=
    eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv V 1)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk (limitConeApex_simplicialProductCone V 1).symm) ≪≫
      apexIso
  let iIso : HomotopyCategory.mk ((evalAtDegree X 1).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (U.degree 1)) :=
    eqToIso (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv U 1))
  have hEdge1 : homMk (SimplicialObjectIn.edgeAtDegree α 1) =
      iIso.inv ≫ homMk (α.map (evalAtDegree X 1)) ≫
        eqToHom (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv V 1)) :=
    hEdgeEq (evalAtDegree_app_functionSpaceVertexEquiv U 1).symm
      (evalAtDegree_app_functionSpaceVertexEquiv V 1).symm _ _ rfl
  have hSq : homMk (α.map (evalAtDegree X 1)) ≫ jIso.hom = iIso.hom ≫ homMk f := by
    apply hq.hom_ext
    intro a
    obtain ⟨j⟩ := a
    have hNat1 := edgeAtDegree_naturality_homMk α (SimplexCategory.δ (1 : Fin 2))
    have hNat0 := edgeAtDegree_naturality_homMk α (SimplexCategory.δ (0 : Fin 2))
    fin_cases j
    · have hleg : apexIso.hom ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) =
          homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex ⟨0⟩)) ≫
            (baseIso ⟨0⟩).hom := htoQ ⟨0⟩
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hq0))).1
      simp only [Category.assoc]
      change homMk (α.map (evalAtDegree X 1)) ≫ jIso.hom ≫
          homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫ eqToHom (congrArg HomotopyCategory.mk hq0) =
        iIso.hom ≫ homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
          eqToHom (congrArg HomotopyCategory.mk hq0)
      rw [hf0]
      dsimp only [jIso]
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
        ← Category.assoc apexIso.hom, hleg]
      dsimp only [baseIso]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
      rw [← Category.assoc (homMk (limitConeLeg (simplicialProductCone V 1) _)), hLegV0]
      simp only [Category.assoc, eqToHom_trans_assoc]
      have h1 : homMk (α.map (evalAtDegree X 1)) ≫
          eqToHom (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv V 1)) =
          iIso.hom ≫ homMk (SimplicialObjectIn.edgeAtDegree α 1) := by
        rw [hEdge1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [← Category.assoc (homMk (α.map (evalAtDegree X 1))), h1, Category.assoc,
        ← Category.assoc (homMk (SimplicialObjectIn.edgeAtDegree α 1)), hNat1,
        Category.assoc]
      change iIso.hom ≫ homMk U.face₁ ≫ e0.hom ≫ e0.inv = iIso.hom ≫ homMk U.face₁
      rw [Iso.hom_inv_id, Category.comp_id]
    · have hleg : apexIso.hom ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) =
          homMk (limitConeLeg (simplicialProductCone V 1) (discreteVertex ⟨1⟩)) ≫
            (baseIso ⟨1⟩).hom := htoQ ⟨1⟩
      apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk hq1))).1
      simp only [Category.assoc]
      change homMk (α.map (evalAtDegree X 1)) ≫ jIso.hom ≫
          homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫ eqToHom (congrArg HomotopyCategory.mk hq1) =
        iIso.hom ≫ homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
          eqToHom (congrArg HomotopyCategory.mk hq1)
      rw [hf1]
      dsimp only [jIso]
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
        ← Category.assoc apexIso.hom, hleg]
      dsimp only [baseIso]
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id]
      rw [← Category.assoc (homMk (limitConeLeg (simplicialProductCone V 1) _)), hLegV1]
      simp only [Category.assoc, eqToHom_trans_assoc]
      have h1 : homMk (α.map (evalAtDegree X 1)) ≫
          eqToHom (congrArg HomotopyCategory.mk (evalAtDegree_app_functionSpaceVertexEquiv V 1)) =
          iIso.hom ≫ homMk (SimplicialObjectIn.edgeAtDegree α 1) := by
        rw [hEdge1, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      rw [← Category.assoc (homMk (α.map (evalAtDegree X 1))), h1, Category.assoc,
        ← Category.assoc (homMk (SimplicialObjectIn.edgeAtDegree α 1)), hNat0,
        Category.assoc]
      change iIso.hom ≫ homMk U.face₀ ≫ e0.hom ≫ e0.inv = iIso.hom ≫ homMk U.face₀
      rw [Iso.hom_inv_id, Category.comp_id]
  exact areHomotopic_of_commSq (f := α.map (evalAtDegree X 1)) (g := f) iIso jIso hSq

/-- **HTT Remark 6.5.3.3 (degree `1`, necessity).** If `U` is a hypercovering, then for any binary
product diagram `q` of `(U₀, U₀)` and any morphism `f : U₁ ⟶ U₀ × U₀` realizing `(d₁, d₀)`, `f` is
an effective epimorphism. -/
theorem IsHypercovering.isEffectiveEpimorphism_to_binaryProduct {X : SSet.{u}} [X.Quasicategory]
    {U : SimplicialObjectIn X} (hU : IsHypercovering U)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 2)))) ⟶ X}
    (hq : IsProductDiagram q)
    (hq0 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨0⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (hq1 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨1⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (f : Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex q))
    (hf0 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq0) = homMk U.face₁)
    (hf1 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq1) = homMk U.face₀) :
    IsEffectiveEpimorphism f := by
  obtain ⟨v, α, hα, hepi⟩ := hU 1
  exact (isEffectiveEpimorphism_iff_of_areHomotopic
    (areHomotopic_coskeletonUnit_zero_degree_one U hα hq hq0 hq1 f hf0 hf1)).1 hepi

/-- **HTT Remark 6.5.3.3 (degree `1`, equivalence).** When `X` admits countable limits (in
particular, in any ∞-topos), the `n = 1` hypercovering condition for `U` holds if and only if
`(d₁, d₀) : U₁ ⟶ U₀ × U₀` is an effective epimorphism. -/
theorem isHypercovering_degree_one_iff {X : SSet.{u}} [X.Quasicategory]
    (hX : SimplicialCoskeleton.AdmitsCountableLimits X) (U : SimplicialObjectIn X)
    {q : simplicialJoin (Δ[0] : SSet.{u}) (nerve (Discrete (ULift.{u} (Fin 2)))) ⟶ X}
    (hq : IsProductDiagram q)
    (hq0 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨0⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (hq1 : (simplicialJoinInr (Δ[0] : SSet.{u}) _ ≫ q).app (op ⦋0⦌) (discreteVertex ⟨1⟩) =
      SSet.yonedaEquiv (U.degree 0))
    (f : Edge (SSet.yonedaEquiv (U.degree 1)) (limitConeApex q))
    (hf0 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨0⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq0) = homMk U.face₁)
    (hf1 : homMk f ≫ homMk (limitConeLeg q (discreteVertex ⟨1⟩)) ≫
        eqToHom (congrArg HomotopyCategory.mk hq1) = homMk U.face₀) :
    (∃ (v : (simplicialObjectCategory X) _⦋0⦌)
        (α : Edge (functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X U) v),
        IsCoskeletonUnit 0 α ∧ IsEffectiveEpimorphism (α.map (evalAtDegree X 1))) ↔
      IsEffectiveEpimorphism f := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialObjectCategory X).Quasicategory := quasicategory_ihom _ X
  let : (SimplicialCoskeleton.truncatedIndex.{u} 0).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((ihom (SimplicialCoskeleton.truncatedIndex.{u} 0)).obj X).Quasicategory :=
    quasicategory_ihom _ X
  constructor
  · rintro ⟨v, α, hα, hepi⟩
    exact (isEffectiveEpimorphism_iff_of_areHomotopic
      (areHomotopic_coskeletonUnit_zero_degree_one U hα hq hq0 hq1 f hf0 hf1)).1 hepi
  · intro hf
    obtain ⟨R⟩ := SimplicialCoskeleton.nonempty_rightExtension 0 X hX
    obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 R.adjunction
    have hα := isCoskeletonUnit_adjunctionUnit R η hη U
    exact ⟨_, η.component _, hα,
      (isEffectiveEpimorphism_iff_of_areHomotopic
        (areHomotopic_coskeletonUnit_zero_degree_one U hα hq hq0 hq1 f hf0 hf1)).2 hf⟩

/-! #### Section 4C: Coskeletality monotonicity, Čech nerves, and effective hypercoverings -/

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_commaProjection_of_range_eq_fullSubcategory {A B : SSet.{u}}
    (i : A ⟶ B) [Mono i] {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (hRange : Subcomplex.range i = fullSubcategory B P₁) (h : P₀ ≤ P₁) (x : A _⦋0⦌) :
    IsIso (PointwiseKanExtension.commaProjection i P₀ x) := by
  let e : A ≅ (fullSubcategory B P₁ : SSet.{u}) :=
    asIso (Subcomplex.toRange i) ≪≫ Subcomplex.eqToIso hRange
  have he : e.hom ≫ (fullSubcategory B P₁).ι = i := by
    dsimp only [e]
    rw [Iso.trans_hom, asIso_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
      Subcomplex.toRange_ι]
  have heInv : e.inv ≫ i = (fullSubcategory B P₁).ι := by
    rw [← he, Iso.inv_hom_id_assoc]
  let Q := P₀.inverseImage (SSet.mapHomotopyCategory i)
  let σA : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm x
  let σB : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm (i.app (op ⦋0⦌) x)
  have hσ : σA ≫ i = σB := by
    dsimp only [σA, σB]
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  let evalB : simplicialJoin (PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x)) (Δ[0] : SSet.{u}) ⟶ B :=
    PointwiseKanExtension.linkEvaluation (fullSubcategory B P₀).ι σB
  have hEvalRange : Subcomplex.range evalB ≤ fullSubcategory B P₁ := by
    apply range_le_fullSubcategory_of_vertices
    intro y
    rcases simplicialJoin_vertex_mem_range _ _ y with ⟨z, rfl⟩ | ⟨z, rfl⟩
    · change P₁ (HomotopyCategory.mk ((simplicialJoinInl _ _ ≫ evalB).app (op ⦋0⦌) z))
      rw [PointwiseKanExtension.linkEvaluation_inl]
      exact h _ ((mem_fullSubcategory_obj_zero P₀ _).1
        ((PointwiseKanExtension.linkProjection _ _).app (op ⦋0⦌) z).property)
    · change P₁ (HomotopyCategory.mk ((simplicialJoinInr _ _ ≫ evalB).app (op ⦋0⦌) z))
      rw [PointwiseKanExtension.linkEvaluation_inr]
      have h1 : σB.app (op ⦋0⦌) z = i.app (op ⦋0⦌) x := by
        dsimp only [σB]; rw [SSet.yonedaEquiv_symm_zero, const_app_zero]
      rw [h1]
      exact (mem_fullSubcategory_obj_zero P₁ _).1
        (hRange ▸ (⟨x, rfl⟩ : i.app (op ⦋0⦌) x ∈ (Subcomplex.range i).obj (op ⦋0⦌)))
  let liftEval : simplicialJoin (PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x)) (Δ[0] : SSet.{u}) ⟶ A :=
    Subcomplex.lift evalB hEvalRange ≫ e.inv
  have hLiftEval : liftEval ≫ i = evalB := by
    dsimp only [liftEval]
    rw [Category.assoc, heInv, Subcomplex.lift_ι]
  have hLiftInr : simplicialJoinInr _ _ ≫ liftEval = σA := by
    apply (cancel_mono i).1
    rw [Category.assoc, hLiftEval, PointwiseKanExtension.linkEvaluation_inr, hσ]
  let toOver : PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x) ⟶ simplicialOvercategory σA :=
    (simplicialOvercategoryHomEquiv σA _).symm ⟨liftEval, hLiftInr⟩
  have hSubLe : fullSubcategory B P₀ ≤ fullSubcategory B P₁ := by
    intro d s hs v
    exact h _ (hs v)
  let toA : PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x) ⟶ A :=
    PointwiseKanExtension.linkProjection (fullSubcategory B P₀).ι σB ≫
      Subcomplex.homOfLE hSubLe ≫ e.inv
  have htoA : toA ≫ i = PointwiseKanExtension.linkProjection (fullSubcategory B P₀).ι σB ≫
      (fullSubcategory B P₀).ι := by
    dsimp only [toA]
    rw [Category.assoc, Category.assoc, heInv, Subcomplex.homOfLE_ι]
  have htoARange : Subcomplex.range toA ≤ fullSubcategory A Q := by
    apply range_le_fullSubcategory_of_vertices
    intro z
    change P₀ (HomotopyCategory.mk ((toA ≫ i).app (op ⦋0⦌) z))
    rw [htoA]
    exact (mem_fullSubcategory_obj_zero P₀ _).1
      ((PointwiseKanExtension.linkProjection (fullSubcategory B P₀).ι σB).app (op ⦋0⦌) z).property
  let toSub : PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x) ⟶ (fullSubcategory A Q : SSet.{u}) :=
    Subcomplex.lift toA htoARange
  let invMap : PointwiseKanExtension.commaLink P₀ (i.app (op ⦋0⦌) x) ⟶
      PointwiseKanExtension.commaLink Q x :=
    pullback.lift toOver toSub (by
      apply (cancel_mono i).1
      rw [Category.assoc, ← Category.assoc toOver, simplicialOvercategoryProjection_homEquiv,
        Equiv.apply_symm_apply, Category.assoc, hLiftEval, PointwiseKanExtension.linkEvaluation_inl,
        Category.assoc, Subcomplex.lift_ι_assoc, htoA])
  refine ⟨invMap, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv σA _).injective
      apply Subtype.ext
      apply (cancel_mono i).1
      rw [Category.id_comp, Category.assoc, pullback.lift_fst,
        simplicialOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc, hLiftEval]
      have h1 := PointwiseKanExtension.commaProjection_inducedCone i P₀ (𝟙 B) x
      simp only [PointwiseKanExtension.inducedCommaCone, Category.comp_id] at h1
      rw [h1]
      have h2 := PointwiseKanExtension.linkEvaluation_on_probe (fullSubcategory A Q).ι σA (𝟙 _)
      rw [Category.id_comp, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h2
      exact congrArg (· ≫ i) h2
    · apply (cancel_mono (fullSubcategory A Q).ι).1
      apply (cancel_mono i).1
      dsimp only [invMap, Q]
      simp only [Category.id_comp, Category.assoc]
      rw [pullback.lift_snd_assoc, Subcomplex.lift_ι_assoc, htoA]
      change (PointwiseKanExtension.commaProjection i P₀ x ≫
          pullback.snd (simplicialOvercategoryProjection σB) (fullSubcategory B P₀).ι) ≫
          (fullSubcategory B P₀).ι = _
      rw [PointwiseKanExtension.commaProjection, PointwiseKanExtension.mapLink,
        pullback.lift_snd, Category.assoc, PointwiseKanExtension.pullPropertyMap_ι]
  · apply pullback.hom_ext
    · apply (simplicialOvercategoryHomEquiv σB _).injective
      apply Subtype.ext
      dsimp only [invMap]
      rw [Category.id_comp, Category.assoc, PointwiseKanExtension.commaProjection,
        PointwiseKanExtension.mapLink_fst, ← Category.assoc, pullback.lift_fst,
        simplicialOvercategoryHomEquiv_change, Equiv.apply_symm_apply, hLiftEval,
        ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp]
      have h2 := PointwiseKanExtension.linkEvaluation_on_probe (fullSubcategory B P₀).ι σB (𝟙 _)
      rw [Category.id_comp, ← prod_id, simplicialJoinBifunctor.map_id, Category.id_comp] at h2
      exact h2
    · apply (cancel_mono (fullSubcategory B P₀).ι).1
      rw [Category.id_comp]
      calc
        ((invMap ≫ PointwiseKanExtension.commaProjection i P₀ x) ≫
            pullback.snd (simplicialOvercategoryProjection σB) (fullSubcategory B P₀).ι) ≫
            (fullSubcategory B P₀).ι
          = invMap ≫ (PointwiseKanExtension.commaProjection i P₀ x ≫
              pullback.snd (simplicialOvercategoryProjection σB) (fullSubcategory B P₀).ι) ≫
              (fullSubcategory B P₀).ι := by simp only [Category.assoc]
        _ = invMap ≫ (PointwiseKanExtension.linkProjection (fullSubcategory A Q).ι σA ≫
              PointwiseKanExtension.pullPropertyMap i P₀) ≫ (fullSubcategory B P₀).ι := by
            rw [PointwiseKanExtension.commaProjection, PointwiseKanExtension.mapLink,
              pullback.lift_snd]
        _ = invMap ≫ PointwiseKanExtension.linkProjection (fullSubcategory A Q).ι σA ≫
              (fullSubcategory A Q).ι ≫ i := by
            rw [Category.assoc, PointwiseKanExtension.pullPropertyMap_ι]
        _ = (invMap ≫ pullback.snd (simplicialOvercategoryProjection σA) (fullSubcategory A Q).ι) ≫
              (fullSubcategory A Q).ι ≫ i := by
            simp only [PointwiseKanExtension.linkProjection, Category.assoc]
        _ = (toSub ≫ (fullSubcategory A Q).ι) ≫ i := by
            rw [pullback.lift_snd, Category.assoc]
        _ = pullback.snd (simplicialOvercategoryProjection σB) (fullSubcategory B P₀).ι ≫
              (fullSubcategory B P₀).ι := by
            rw [Subcomplex.lift_ι, htoA]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a pointwise right Kan extension to an intermediate full subcategory preserves
pointwise right Kan extensions. -/
theorem IsPointwiseRightKan.precomp_of_range_eq_fullSubcategory {A B C : SSet.{u}}
    [C.Quasicategory] (i : A ⟶ B) [Mono i]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory}
    (hRange : Subcomplex.range i = fullSubcategory B P₁) (h : P₀ ≤ P₁)
    {F : B ⟶ C} (hF : IsPointwiseRightKan P₀ F) :
    IsPointwiseRightKan (P₀.inverseImage (SSet.mapHomotopyCategory i)) (i ≫ F) := by
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let O := SSet.opFunctor.{u}
  have hMonoOp : Mono (O.map i) := by
    let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    infer_instance
  let P₀' := PointwiseKanExtension.oppositeObjectProperty P₀
  let P₁' := PointwiseKanExtension.oppositeObjectProperty P₁
  have hLe' : P₀' ≤ P₁' := by
    intro y hy
    obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective z
    dsimp only [P₀', P₁'] at hy ⊢
    change PointwiseKanExtension.oppositeObjectProperty P₀ (HomotopyCategory.mk (SSet.opObjEquiv.symm w)) at hy
    change PointwiseKanExtension.oppositeObjectProperty P₁ (HomotopyCategory.mk (SSet.opObjEquiv.symm w))
    rw [PointwiseKanExtension.oppositeObjectProperty_mk] at hy ⊢
    exact h _ hy
  have hRange' : Subcomplex.range (O.map i) = fullSubcategory B.op P₁' := by
    apply le_antisymm
    · apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨y, rfl⟩ := SSet.opObjEquiv.symm.surjective x
      have hmem : i.app (op ⦋0⦌) y ∈ (fullSubcategory B P₁).obj (op ⦋0⦌) :=
        hRange ▸ ⟨y, rfl⟩
      have heq : (O.map i).app (op ⦋0⦌) (SSet.opObjEquiv.symm y) =
          SSet.opObjEquiv.symm (i.app (op ⦋0⦌) y) := by
        apply SSet.opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        rfl
      dsimp only [P₁']
      rw [heq, PointwiseKanExtension.oppositeObjectProperty_mk]
      exact (mem_fullSubcategory_obj_zero P₁ _).1 hmem
    · rintro d z hz
      have hmem : SSet.opObjEquiv z ∈ (Subcomplex.range i).obj (op (SimplexCategory.rev.obj d.unop)) := by
        rw [hRange]
        intro v
        have hv := hz (SimplexCategory.rev.map v)
        have heq : B.op.map (SimplexCategory.rev.map v).op z =
            SSet.opObjEquiv.symm (B.map v.op (SSet.opObjEquiv z)) := by
          apply SSet.opObjEquiv.injective
          have hrhs : SSet.opObjEquiv (SSet.opObjEquiv.symm (B.map v.op (SSet.opObjEquiv z))) =
              B.map v.op (SSet.opObjEquiv z) := Equiv.apply_symm_apply _ _
          refine Eq.trans ?_ hrhs.symm
          change B.map (SimplexCategory.rev.map (SimplexCategory.rev.map v)).op (SSet.opObjEquiv z) =
            B.map v.op (SSet.opObjEquiv z)
          have hrev : SimplexCategory.rev.map (SimplexCategory.rev.map v) = v := by
            apply SimplexCategory.Hom.ext; ext i
            change (((v.toOrderHom i.rev.rev).rev).rev : ℕ) = (v.toOrderHom i : ℕ)
            rw [Fin.rev_rev, Fin.rev_rev]
          rw [hrev]
          rfl
        change PointwiseKanExtension.oppositeObjectProperty P₁
          (HomotopyCategory.mk (B.op.map (SimplexCategory.rev.map v).op z)) at hv
        rw [heq, PointwiseKanExtension.oppositeObjectProperty_mk] at hv
        exact hv
      obtain ⟨w, hw⟩ := hmem
      refine ⟨SSet.opObjEquiv.symm w, ?_⟩
      apply SSet.opObjEquiv.injective
      change i.app _ w = SSet.opObjEquiv z
      exact hw
  have hPropEq : PointwiseKanExtension.oppositeObjectProperty
      (P₀.inverseImage (SSet.mapHomotopyCategory i)) =
      P₀'.inverseImage (SSet.mapHomotopyCategory (O.map i)) := by
    ext y
    obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective z
    have heq : (O.map i).app (op ⦋0⦌) (SSet.opObjEquiv.symm w) =
        SSet.opObjEquiv.symm (i.app (op ⦋0⦌) w) := by
      apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    change PointwiseKanExtension.oppositeObjectProperty
        (P₀.inverseImage (SSet.mapHomotopyCategory i))
        (HomotopyCategory.mk (SSet.opObjEquiv.symm w)) ↔
      PointwiseKanExtension.oppositeObjectProperty P₀
        (HomotopyCategory.mk ((O.map i).app (op ⦋0⦌) (SSet.opObjEquiv.symm w)))
    rw [PointwiseKanExtension.oppositeObjectProperty_mk, heq,
      PointwiseKanExtension.oppositeObjectProperty_mk]
    rfl
  intro x
  rw [SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone, hPropEq, O.map_comp]
  let : IsIso (PointwiseKanExtension.commaProjection (O.map i) P₀' (SSet.opObjEquiv.symm x)) :=
    isIso_commaProjection_of_range_eq_fullSubcategory (O.map i) hRange' hLe' (SSet.opObjEquiv.symm x)
  rw [← PointwiseKanExtension.commaProjection_inducedCone]
  have hCol : IsColimitDiagram (PointwiseKanExtension.inducedCommaCone P₀' (O.map F)
      ((O.map i).app (op ⦋0⦌) (SSet.opObjEquiv.symm x))) := by
    have heq : (O.map i).app (op ⦋0⦌) (SSet.opObjEquiv.symm x) =
        SSet.opObjEquiv.symm (i.app (op ⦋0⦌) x) := by
      apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
    rw [heq]
    exact (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P₀ F (i.app (op ⦋0⦌) x)).1
      (hF (i.app (op ⦋0⦌) x))
  exact (isColimitDiagram_restrict_iff
    (isCofinal_of_isIso (PointwiseKanExtension.commaProjection (O.map i) P₀' (SSet.opObjEquiv.symm x)))
    _).1 hCol

set_option backward.isDefEq.respectTransparency false in
/-- **Transitivity of pointwise right Kan extensions (dual of HTT Proposition 4.3.2.8).**
If `P₀ ≤ P₁` and `F | P₁` is a pointwise right Kan extension of `F | P₀`, then `F` is a pointwise
right Kan extension from `P₁` if and only if it is one from `P₀`. -/
theorem isPointwiseRightKan_iff_of_middleExtension {B C : SSet.{u}}
    [B.Quasicategory] [C.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) (F : B ⟶ C)
    (hMid : IsPointwiseRightKan
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory B P₁).ι ≫ F)) :
    IsPointwiseRightKan P₁ F ↔ IsPointwiseRightKan P₀ F := by
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let T : SSet.{u} := ⊤_ SSet.{u}
  let : T.Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
  let : SSet.InnerFibration (terminal.from C.op) :=
    (quasicategory_iff_innerFibration C.op).1 inferInstance
  let P₀' := PointwiseKanExtension.oppositeObjectProperty P₀
  let P₁' := PointwiseKanExtension.oppositeObjectProperty P₁
  have hLe' : P₀' ≤ P₁' := by
    intro y hy
    obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective z
    change PointwiseKanExtension.oppositeObjectProperty P₀ (HomotopyCategory.mk (SSet.opObjEquiv.symm w)) at hy
    change PointwiseKanExtension.oppositeObjectProperty P₁ (HomotopyCategory.mk (SSet.opObjEquiv.symm w))
    rw [PointwiseKanExtension.oppositeObjectProperty_mk] at hy ⊢
    exact h _ hy
  have hIffOp (P : ObjectProperty B.HomotopyCategory) :
      IsPointwiseRightKan P F ↔
        PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension
          (PointwiseKanExtension.oppositeObjectProperty P)
          ((fullSubcategory B.op (PointwiseKanExtension.oppositeObjectProperty P)).ι ≫ SSet.opFunctor.map F)
          (terminal.from C.op) (terminal.from B.op) (SSet.opFunctor.map F) := by
    constructor
    · intro hP
      refine ⟨rfl, terminal.hom_ext _ _, fun y ↦ ?_⟩
      obtain ⟨w, rfl⟩ := SSet.opObjEquiv.symm.surjective y
      have hCol := (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F w).1 (hP w)
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal]
      exact hCol
    · intro hP x
      apply (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone P F x).2
      have hRel := hP.pointwise (SSet.opObjEquiv.symm x)
      rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal] at hRel
  rw [hIffOp P₁, hIffOp P₀]
  have hMidOp : PointwiseKanExtension.IsPointwiseRelativeLeftKanExtension
      (P₀'.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B.op P₁').ι))
      ((fullSubcategory (fullSubcategory B.op P₁' : SSet.{u})
        (P₀'.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B.op P₁').ι))).ι ≫
          ((fullSubcategory B.op P₁').ι ≫ SSet.opFunctor.map F))
      (terminal.from C.op)
      ((fullSubcategory B.op P₁').ι ≫ terminal.from B.op)
      ((fullSubcategory B.op P₁').ι ≫ SSet.opFunctor.map F) := by
    let e := PointwiseKanExtension.fullSubcategoryOppositeIso P₁
    refine ⟨rfl, terminal.hom_ext _ _, fun y ↦ ?_⟩
    rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
      isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal]
    let z := e.inv.app (op ⦋0⦌) y
    obtain ⟨w, hw⟩ := SSet.opObjEquiv.symm.surjective z
    have hLim := hMid w
    have hCol := (SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
      ((fullSubcategory B P₁).ι ≫ F) w).1 hLim
    -- Transport along the isomorphism `e : (fullSubcategory B P₁).op ≅ fullSubcategory B.op P₁'`.
    let Q₁ := PointwiseKanExtension.oppositeObjectProperty
      (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
    let Q₂ := P₀'.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B.op P₁').ι)
    have hQeq : Q₂.inverseImage (SSet.mapHomotopyCategory e.hom) = Q₁ := by
      ext a
      obtain ⟨b, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective a
      obtain ⟨c, rfl⟩ := SSet.opObjEquiv.symm.surjective b
      have hev : (fullSubcategory B.op P₁').ι.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)) =
          SSet.opObjEquiv.symm ((fullSubcategory B P₁).ι.app (op ⦋0⦌) c) := by
        have h1 := ConcreteCategory.congr_hom
          (NatTrans.congr_app (PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι P₁) (op ⦋0⦌))
          (SSet.opObjEquiv.symm c)
        exact h1.trans (by apply SSet.opObjEquiv.injective; rw [Equiv.apply_symm_apply]; rfl)
      change PointwiseKanExtension.oppositeObjectProperty P₀
          (HomotopyCategory.mk ((fullSubcategory B.op P₁').ι.app (op ⦋0⦌)
            (e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm c)))) ↔
        PointwiseKanExtension.oppositeObjectProperty
          (P₀.inverseImage (SSet.mapHomotopyCategory (fullSubcategory B P₁).ι))
          (HomotopyCategory.mk (SSet.opObjEquiv.symm c))
      rw [hev, PointwiseKanExtension.oppositeObjectProperty_mk,
        PointwiseKanExtension.oppositeObjectProperty_mk]
      rfl
    let : IsIso (PointwiseKanExtension.commaProjection e.hom Q₂ (SSet.opObjEquiv.symm w)) := by
      apply isIso_commaProjection_of_range_eq_fullSubcategory e.hom
        (P₁ := ⊤) (by
          apply le_antisymm (fun _ _ _ _ ↦ trivial)
          rintro d s _
          exact ⟨e.inv.app d s, ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id d) s⟩)
        (fun _ _ ↦ trivial)
    have hew : e.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm w) = y := by
      rw [hw]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋0⦌)) y
    have hFcomp : e.hom ≫ (fullSubcategory B.op P₁').ι ≫ SSet.opFunctor.map F =
        SSet.opFunctor.map ((fullSubcategory B P₁).ι ≫ F) := by
      rw [← Category.assoc, PointwiseKanExtension.fullSubcategoryOppositeIso_hom_ι, SSet.opFunctor.map_comp]
    have hCone := PointwiseKanExtension.commaProjection_inducedCone e.hom Q₂
      ((fullSubcategory B.op P₁').ι ≫ SSet.opFunctor.map F) (SSet.opObjEquiv.symm w)
    rw [← hew]
    apply (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (PointwiseKanExtension.commaProjection e.hom Q₂ (SSet.opObjEquiv.symm w))) _).2
    rw [hCone, hQeq, hFcomp]
    exact hCol
  exact PointwiseKanExtension.isPointwiseRelativeLeftKanExtension_iff_of_middleExtension
    hLe' (SSet.opFunctor.map F) (terminal.from C.op) (terminal.from B.op) hMidOp

/-- Monotonicity of pointwise right Kan extensions: if `P₀ ≤ P₁` and `F` is a pointwise right Kan
extension from `P₀`, then `F` is also a pointwise right Kan extension from `P₁`. -/
theorem IsPointwiseRightKan.of_le {B C : SSet.{u}} [B.Quasicategory] [C.Quasicategory]
    {P₀ P₁ : ObjectProperty B.HomotopyCategory} (h : P₀ ≤ P₁) {F : B ⟶ C}
    (hF : IsPointwiseRightKan P₀ F) :
    IsPointwiseRightKan P₁ F := by
  have hRange : Subcomplex.range (fullSubcategory B P₁).ι = fullSubcategory B P₁ := by
    apply le_antisymm
    · rintro d _ ⟨x, rfl⟩; exact x.property
    · intro d x hx; exact ⟨⟨x, hx⟩, rfl⟩
  have hMid := hF.precomp_of_range_eq_fullSubcategory (fullSubcategory B P₁).ι hRange h
  exact (isPointwiseRightKan_iff_of_middleExtension h F hMid).2 hF

/-- The object property on `N(Δ_+)ᵒᵖ` selecting `[0]` alone. -/
private def augmentedDegreeZeroProperty :
    ObjectProperty (augmentedSimplicialObjectIndex.{u}).HomotopyCategory := fun X ↦
  augmentedSimplexDegree ((AsSmall.down).obj ((SSet.HomotopyCategory.objEquiv X).obj 0).unop) = 0

/-- The object property on `N(Δ_+)ᵒᵖ` selecting all non-empty ordinals (degree `≥ 0`). -/
private def augmentedNonNegativeProperty :
    ObjectProperty (augmentedSimplicialObjectIndex.{u}).HomotopyCategory := fun X ↦
  0 ≤ augmentedSimplexDegree ((AsSmall.down).obj ((SSet.HomotopyCategory.objEquiv X).obj 0).unop)

set_option backward.isDefEq.respectTransparency false in
private theorem range_simplicialObjectAugmentationInclusion :
    Subcomplex.range simplicialObjectAugmentationInclusion.{u} =
      fullSubcategory augmentedSimplicialObjectIndex.{u} augmentedNonNegativeProperty.{u} := by
  apply le_antisymm
  · apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨m, rfl⟩ := exists_eq_simplexVertex x
    have hx : simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌) (simplexVertex.{u} m) =
        augmentedSimplexVertex.{u} m := by
      rw [simplicialObjectAugmentationInclusion_eq]
      change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) (simplexVertex.{u} m)) = _
      have hinv := nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) (nerveVertex (AsSmall.up.obj ⦋m⦌))
      rw [show simplexVertex.{u} m = SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌)) from rfl,
        hinv]
      apply ComposableArrows.ext₀
      rfl
    rw [hx]
    change (0 : ℤ) ≤ (m : ℤ)
    omega
  · rintro ⟨⟨k⟩⟩ z hz
    have hdeg (i : Fin (k + 1)) :
        0 ≤ augmentedSimplexDegree ((AsSmall.down).obj (z.obj i).unop) :=
      hz (SimplexCategory.const ⦋0⦌ ⦋k⦌ i)
    have hNonStar (i : Fin (k + 1)) : ∃ s : SimplexCategory, (z.obj i).unop = AsSmall.up.obj (WithInitial.of s) := by
      cases h : (z.obj i).unop with
      | up a =>
        cases a with
        | star =>
          have := hdeg i
          rw [h] at this
          change (0 : ℤ) ≤ (-1 : ℤ) at this
          omega
        | of s => exact ⟨s, rfl⟩
    choose s hs using hNonStar
    let mapAux {i j : Fin (k + 1)} (hij : i ⟶ j) : s j ⟶ s i :=
      AugmentedSimplexCategory.inclusion.preimage
        (AsSmall.down.map (eqToHom (Opposite.unop_injective (hs i)).symm ≫ z.map hij ≫
          eqToHom (Opposite.unop_injective (hs j))).unop)
    have hmapAux {i j : Fin (k + 1)} (hij : i ⟶ j) :
        AugmentedSimplexCategory.inclusion.map (mapAux hij) =
          AsSmall.down.map (eqToHom (Opposite.unop_injective (hs i)).symm ≫ z.map hij ≫
            eqToHom (Opposite.unop_injective (hs j))).unop :=
      AugmentedSimplexCategory.inclusion.map_preimage _
    let F : ComposableArrows (AsSmall.{u} SimplexCategory)ᵒᵖ k :=
      { obj := fun i ↦ op (AsSmall.up.obj (s i))
        map := fun {i j} hij ↦ (AsSmall.up.map (mapAux hij)).op
        map_id := fun i ↦ by
          apply Quiver.Hom.unop_inj; apply ULift.ext
          apply AugmentedSimplexCategory.inclusion.map_injective
          change AugmentedSimplexCategory.inclusion.map (mapAux (𝟙 i)) =
            AugmentedSimplexCategory.inclusion.map (𝟙 (s i))
          have hzid : z.map (𝟙 i) = 𝟙 (z.obj i) := CategoryTheory.Functor.map_id z i
          rw [hmapAux, hzid, Category.id_comp, eqToHom_trans, eqToHom_refl, unop_id]
          exact (AsSmall.down.map_id _).trans (AugmentedSimplexCategory.inclusion.map_id (s i)).symm
        map_comp := fun {i j l} hij hjl ↦ by
          apply Quiver.Hom.unop_inj; apply ULift.ext
          apply AugmentedSimplexCategory.inclusion.map_injective
          change AugmentedSimplexCategory.inclusion.map (mapAux (hij ≫ hjl)) =
            AugmentedSimplexCategory.inclusion.map (mapAux hjl ≫ mapAux hij)
          have hzcomp : z.map (hij ≫ hjl) = z.map hij ≫ z.map hjl :=
            CategoryTheory.Functor.map_comp z hij hjl
          rw [CategoryTheory.Functor.map_comp, hmapAux, hmapAux, hmapAux, hzcomp]
          simp only [← AsSmall.down.map_comp, ← unop_comp, Category.assoc,
            eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
    refine ⟨(nerveOpIso (AsSmall.{u} SimplexCategory)).hom.app (op ⦋k⦌) F, ?_⟩
    rw [simplicialObjectAugmentationInclusion_eq]
    change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋k⦌)
      (((nerveOpIso (AsSmall.{u} SimplexCategory)).hom ≫
        (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).app (op ⦋k⦌) F) = z
    rw [Iso.hom_inv_id]
    have hObj (i : Fin (k + 1)) :
        ((nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋k⦌) F).obj i =
          z.obj i :=
      Opposite.unop_injective (hs i).symm
    refine Functor.ext_of_iso (NatIso.ofComponents (fun i ↦ eqToIso (hObj i)) ?_) hObj
    intro i j hij
    apply Quiver.Hom.unop_inj; apply ULift.ext
    simp only [eqToIso.hom, unop_comp]
    change AsSmall.down.map (eqToHom (hObj j)).unop ≫
        AugmentedSimplexCategory.inclusion.map (mapAux hij) =
      AsSmall.down.map (z.map hij).unop ≫ AsSmall.down.map (eqToHom (hObj i)).unop
    rw [hmapAux]
    simp only [← Functor.map_comp, ← unop_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]

private instance mono_simplicialObjectAugmentationInclusion :
    Mono simplicialObjectAugmentationInclusion.{u} := by
  rw [simplicialObjectAugmentationInclusion_eq]
  have hFaith : (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op.Faithful :=
    ⟨fun {X Y} {f g} hfg ↦
      Quiver.Hom.unop_inj (ULift.ext (AugmentedSimplexCategory.inclusion.map_injective
        (congrArg (fun k : (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op.obj X ⟶
          (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op.obj Y ↦
          AsSmall.down.map k.unop) hfg)))⟩
  have hMonoNerve : Mono (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op) :=
    LeanFormalizations.Quasicategories.nerveMap_mono_of_injective _ fun a b h ↦ by
      apply Opposite.unop_injective
      have h1 := congrArg (fun x : (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ ↦ AsSmall.down.obj x.unop) h
      cases a with | op a =>
      cases b with | op b =>
      cases a with | up sa =>
      cases b with | up sb =>
      change WithInitial.of sa = WithInitial.of sb at h1
      cases h1
      rfl
  refine ⟨fun {W} f g h ↦ ?_⟩
  have h1 : f ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv =
      g ≫ (nerveOpIso (AsSmall.{u} SimplexCategory)).inv :=
    hMonoNerve.right_cancellation _ _ (((Category.assoc _ _ _).trans h).trans (Category.assoc _ _ _).symm)
  exact (IsIso.mono_of_iso (nerveOpIso (AsSmall.{u} SimplexCategory)).inv).right_cancellation _ _ h1

set_option backward.isDefEq.respectTransparency false in
/-- **Čech nerves of morphisms to a final object are `0`-coskeletal.** If `V` is a Čech nerve whose
augmentation vertex `V₋₁` is final in `X`, then `V.forget` is a pointwise right Kan extension of its
degree-`0` truncation (`0`-coskeletal). -/
theorem isPointwiseRightKan_zero_of_isCechNerve_isFinal {X : SSet.{u}} [X.Quasicategory]
    {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerve V)
    (hFin : IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex)) :
    IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) V.forget := by
  let : (augmentedSimplicialObjectIndex.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).Quasicategory
  have hLe0 : augmentedDegreeZeroProperty.{u} ≤ truncatedAugmentedSimplexProperty.{u} 0 :=
    fun _ h ↦ le_of_eq h
  have hLeNN : augmentedDegreeZeroProperty.{u} ≤ augmentedNonNegativeProperty.{u} :=
    fun _ h ↦ le_of_eq h.symm
  -- Step 1: On `N(Δ_+^{≤ 0})ᵒᵖ`, `V` is a pointwise right Kan extension from `{[0]}`.
  have hMid : IsPointwiseRightKan
      (augmentedDegreeZeroProperty.{u}.inverseImage
        (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))
      ((truncatedAugmentedSimplexIndex.{u} 0).ι ≫ V) := by
    let : (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}).Quasicategory :=
      fullSubcategory_quasicategory _
    let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    let T : SSet.{u} := ⊤_ SSet.{u}
    let : T.Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 T) terminalIsTerminal).2 ⟨SSet.innerFibrations.id_mem _⟩
    let : SSet.InnerFibration (terminal.from X.op) :=
      (quasicategory_iff_innerFibration X.op).1 inferInstance
    intro y
    have hydeg : augmentedSimplexDegree ((AsSmall.down).obj (y.val.obj 0).unop) ≤ 0 :=
      y.property (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)
    rcases augDegree_cases (y.val.obj 0) hydeg with hStar | hZero
    · -- At `y = [-1]`, the outgoing comma to `{[0]}` is empty and `V([-1])` is final.
      have hEmpty : ∀ d : SimplexCategoryᵒᵖ,
          IsEmpty ((PointwiseKanExtension.relativeCoLink
            (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
              (augmentedDegreeZeroProperty.{u}.inverseImage
                (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι
            (SSet.yonedaEquiv.symm y)).obj d) := by
        intro d
        cases d with | op d =>
        cases d with | mk len =>
        refine ⟨fun z ↦ ?_⟩
        let e : (Δ[1] : SSet.{u}) ⟶ (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}) :=
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋len⦌ 0)) ≫
            (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm y) Δ[len]
              (SSet.yonedaEquiv.symm ((pullback.fst
                (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm y)) _).app (op ⦋len⦌) z))).val
        let ch : ComposableArrows (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ 1 :=
          SSet.yonedaEquiv (e ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι)
        have hch0 : ch.obj 0 = op (AsSmall.up.obj WithInitial.star) := by
          have hδ1 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫ (simplicialJoinStdIso 0 0).inv =
              simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
            congr 1; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
          have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
            (e ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι)
          have h1 : ch.obj 0 = (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) ≫
              e ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι)).obj 0 :=
            congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
          rw [h1]
          dsimp only [e]
          rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hδ1,
            simplicialJoinInl_naturality, Category.id_comp,
            (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm y) _ _).property,
            SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
          exact hStar
        have hch1 : augmentedSimplexDegree ((AsSmall.down).obj (ch.obj 1).unop) = 0 := by
          have hδ0 : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ (simplicialJoinStdIso 0 0).inv =
              simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
            rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
            congr 1; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
          have hn := SSet.yonedaEquiv_naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)
            (e ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι)
          have h1 : ch.obj 1 = (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫
              e ≫ (truncatedAugmentedSimplexIndex.{u} 0).ι)).obj 0 :=
            congrArg (fun a : ComposableArrows _ 0 ↦ a.obj 0) hn
          have hMorph : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e =
              stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋len⦌ 0) ≫
                SSet.yonedaEquiv.symm ((pullback.snd
                  (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm y))
                  (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                    (augmentedDegreeZeroProperty.{u}.inverseImage
                      (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι).app (op ⦋len⦌) z) ≫
                (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                  (augmentedDegreeZeroProperty.{u}.inverseImage
                    (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι := by
            dsimp only [e]
            rw [← Category.assoc, ← Category.assoc, hδ0, simplicialJoinInr_naturality,
              Category.assoc, ← simplicialUndercategoryProjection_homEquiv,
              SSet.yonedaEquiv_symm_comp]
            have hcond := ConcreteCategory.congr_hom
              (NatTrans.congr_app (pullback.condition
                (f := simplicialUndercategoryProjection (SSet.yonedaEquiv.symm y))
                (g := (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                  (augmentedDegreeZeroProperty.{u}.inverseImage
                    (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι)) (op ⦋len⦌)) z
            simp only [NatTrans.comp_app, types_comp_apply] at hcond
            rw [hcond, ← SSet.yonedaEquiv_symm_comp]
          have hSubEq : (SSet.yonedaEquiv (X := augmentedSimplicialObjectIndex.{u})
              (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) ≫ e ≫
                (truncatedAugmentedSimplexIndex.{u} 0).ι)) =
              ((truncatedAugmentedSimplexIndex.{u} 0).ι).app (op ⦋0⦌)
                (((fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                  (augmentedDegreeZeroProperty.{u}.inverseImage
                    (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι).app (op ⦋0⦌)
                  ((fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                    (augmentedDegreeZeroProperty.{u}.inverseImage
                      (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).toSSet.map
                    (SimplexCategory.const ⦋0⦌ ⦋len⦌ 0).op
                    ((pullback.snd (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm y))
                      (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
                        (augmentedDegreeZeroProperty.{u}.inverseImage
                          (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι).app (op ⦋len⦌) z))) := by
            rw [← Category.assoc, hMorph, Category.assoc, Category.assoc,
              ← Category.assoc (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋len⦌ 0)),
              SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
            rfl
          rw [h1, hSubEq]
          have hmem := ((pullback.snd (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm y))
            (fullSubcategory (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u})
              (augmentedDegreeZeroProperty.{u}.inverseImage
                (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))).ι).app (op ⦋len⦌) z).property
            (SimplexCategory.const ⦋0⦌ ⦋len⦌ 0)
          exact hmem
        have hch1' : ch.obj 1 = op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) := by
          rcases augDegree_cases (ch.obj 1) (le_of_eq hch1) with h | h
          · rw [h] at hch1; change (-1 : ℤ) = 0 at hch1; omega
          · exact h
        let g : op (AsSmall.up.obj WithInitial.star) ⟶ op (AsSmall.up.obj (WithInitial.of ⦋0⦌)) :=
          eqToHom hch0.symm ≫ ch.map (homOfLE (Fin.zero_le (1 : Fin 2))) ≫ eqToHom hch1'
        exact WithInitial.false_of_to_star g.unop.down
      refine (isLimitDiagram_of_isEmpty hEmpty _).2 ?_
      have hApex : limitConeApex
          (PointwiseKanExtension.inducedRightCommaCone
            (augmentedDegreeZeroProperty.{u}.inverseImage
              (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))
            ((truncatedAugmentedSimplexIndex.{u} 0).ι ≫ V) y) =
          V.app (op ⦋0⦌) augmentedEmptyVertex := by
        rw [limitConeApex, PointwiseKanExtension.inducedRightCommaCone, ← Category.assoc,
          PointwiseKanExtension.coLinkEvaluation_inl, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        have hy : y.val = augmentedEmptyVertex.{u} := ComposableArrows.ext₀ hStar
        change V.app (op ⦋0⦌) y.val = _
        rw [hy]
      exact hApex.symm ▸ hFin
    · -- At `y = [0]`, `y` belongs to `{[0]}`, so the comma cone is a limit diagram automatically.
      let : (truncatedAugmentedSimplexIndex.{u} 0 : SSet.{u}).op.Quasicategory :=
        LeanFormalizations.Quasicategories.quasicategory_op
      rw [SimplicialCoskeleton.isLimitDiagram_iff_oppositeRightCommaCone]
      have hmem : PointwiseKanExtension.oppositeObjectProperty
          (augmentedDegreeZeroProperty.{u}.inverseImage
            (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι))
          (HomotopyCategory.mk (SSet.opObjEquiv.symm y)) := by
        rw [PointwiseKanExtension.oppositeObjectProperty_mk]
        change augmentedSimplexDegree ((AsSmall.down).obj (y.val.obj 0).unop) = 0
        rw [hZero]; rfl
      have hRel := PointwiseKanExtension.isRelativeColimitDiagram_inducedCommaCone_of_included
        (P := PointwiseKanExtension.oppositeObjectProperty
          (augmentedDegreeZeroProperty.{u}.inverseImage
            (SSet.mapHomotopyCategory (truncatedAugmentedSimplexIndex.{u} 0).ι)))
        (p := terminal.from X.op)
        (SSet.opFunctor.map ((truncatedAugmentedSimplexIndex.{u} 0).ι ≫ V))
        (SSet.opObjEquiv.symm y) hmem
      rwa [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared,
        isRelativeColimitDiagram_iff_isColimitDiagram_of_isTerminal terminalIsTerminal] at hRel
  -- Step 2: By HTT Proposition 4.3.2.8, `V` is a pointwise right Kan extension from `{[0]}`.
  have hV0 : IsPointwiseRightKan augmentedDegreeZeroProperty.{u} V :=
    (isPointwiseRightKan_iff_of_middleExtension hLe0 V hMid).1 hV
  -- Step 3: Restrict `V` along `N(Δ)ᵒᵖ ↪ N(Δ_+)ᵒᵖ` to get `V.forget` is `0`-coskeletal.
  have hForget := hV0.precomp_of_range_eq_fullSubcategory
    simplicialObjectAugmentationInclusion.{u}
    range_simplicialObjectAugmentationInclusion hLeNN
  have hPropEq : augmentedDegreeZeroProperty.{u}.inverseImage
      (SSet.mapHomotopyCategory simplicialObjectAugmentationInclusion.{u}) =
      SimplicialCoskeleton.diagramDegreeAtMost.{u} 0 := by
    ext y
    obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨m, rfl⟩ := exists_eq_simplexVertex z
    have hx : simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌) (simplexVertex.{u} m) =
        augmentedSimplexVertex.{u} m := by
      rw [simplicialObjectAugmentationInclusion_eq]
      change (nerveMap (AsSmall.down ⋙ AugmentedSimplexCategory.inclusion ⋙ AsSmall.up).op).app (op ⦋0⦌)
        ((nerveOpIso (AsSmall.{u} SimplexCategory)).inv.app (op ⦋0⦌) (simplexVertex.{u} m)) = _
      have hinv := nerveOpIso_inv_app (AsSmall.{u} SimplexCategory) (nerveVertex (AsSmall.up.obj ⦋m⦌))
      rw [show simplexVertex.{u} m = SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌)) from rfl,
        hinv]
      apply ComposableArrows.ext₀; rfl
    change augmentedDegreeZeroProperty.{u}
        (HomotopyCategory.mk (simplicialObjectAugmentationInclusion.{u}.app (op ⦋0⦌) (simplexVertex.{u} m))) ↔
      SimplicialCoskeleton.diagramDegreeAtMost.{u} 0
        (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))))
    rw [hx, SimplicialCoskeleton.diagramDegreeAtMost, PointwiseKanExtension.oppositeObjectProperty_mk]
    change ((m : ℤ) = 0) ↔ ((m : WithBot ℕ) ≤ (0 : WithBot ℕ))
    constructor
    · intro hm; have : m = 0 := by omega
      subst this; exact le_rfl
    · intro hm; have : m ≤ 0 := WithBot.coe_le_coe.1 hm
      omega
  rw [hPropEq] at hForget
  exact hForget

private theorem edge_id_map {A B : SSet.{u}} (f : A ⟶ B) (a : A _⦋0⦌) :
    (Edge.id a).map f = Edge.id (f.app (op ⦋0⦌) a) := by
  ext
  exact ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ (0 : Fin 1)).op) a

set_option backward.isDefEq.respectTransparency false in
/-- **Čech nerves of effective epimorphisms to a final object are hypercoverings.**
If `f : c ⟶ t` is an effective epimorphism to a final object `t` of `X` and `V` is a Čech nerve
of `f`, then `V.forget` is a hypercovering of `X`. -/
theorem isHypercovering_of_isCechNerveOf_isFinal {X : SSet.{u}} [X.Quasicategory]
    {c t : X _⦋0⦌} {f : Edge c t} (ht : IsFinal X t) (hf : IsEffectiveEpimorphism f)
    {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerveOf V f) :
    IsHypercovering V.forget := by
  let : (simplexCategoryNerve.{u}).Quasicategory :=
    inferInstanceAs (nerve (AsSmall.{u} SimplexCategory)).Quasicategory
  let : (simplexCategoryNerve.{u}).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  have hFin : IsFinal X (V.app (op ⦋0⦌) augmentedEmptyVertex) := by
    rwa [hV.augmentation]
  have hKan0 : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} 0) V.forget :=
    isPointwiseRightKan_zero_of_isCechNerve_isFinal hV.1 hFin
  intro n
  cases n with
  | zero =>
    have hf' : IsEffectiveEpimorphism (f.ofEq hV.degree_zero.symm rfl) := by
      have h : AreHomotopic (SSet.yonedaEquiv.symm f.edge)
          (SSet.yonedaEquiv.symm (f.ofEq hV.degree_zero.symm rfl).edge) :=
        areHomotopic_of_commSq (f := f) (g := f.ofEq hV.degree_zero.symm rfl)
          (eqToIso (congrArg HomotopyCategory.mk hV.degree_zero.symm)) (Iso.refl _) (by
            have h1 : ∀ {a b a' : X _⦋0⦌} (ha : a = a') (e : Edge a b),
                homMk e = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk (e.ofEq ha rfl) := by
              intro a b a' ha e; subst ha; rw [show e.ofEq rfl rfl = e from Edge.ext rfl]; simp
            simpa using h1 hV.degree_zero.symm f)
      exact (isEffectiveEpimorphism_iff_of_areHomotopic h).1 hf
    exact (isHypercovering_degree_zero_iff V.forget ht (f.ofEq hV.degree_zero.symm rfl)).2 hf'
  | succ k =>
    have hLe : SimplicialCoskeleton.diagramDegreeAtMost.{u} 0 ≤
        SimplicialCoskeleton.diagramDegreeAtMost.{u} (k : WithBot ℕ) := by
      intro y hy
      obtain ⟨z, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
      obtain ⟨m, rfl⟩ := exists_eq_simplexVertex z
      change SimplicialCoskeleton.diagramDegreeAtMost.{u} 0
        (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌)))) at hy
      change SimplicialCoskeleton.diagramDegreeAtMost.{u} (k : WithBot ℕ)
        (HomotopyCategory.mk (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋m⦌))))
      rw [SimplicialCoskeleton.diagramDegreeAtMost, PointwiseKanExtension.oppositeObjectProperty_mk] at hy ⊢
      exact le_trans hy (WithBot.coe_le_coe.2 (Nat.zero_le k))
    have hKank : IsPointwiseRightKan (SimplicialCoskeleton.diagramDegreeAtMost.{u} k) V.forget :=
      hKan0.of_le hLe
    let u := functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op X V.forget
    refine ⟨u, Edge.id u, ⟨?_, ?_⟩, ?_⟩
    · rwa [Equiv.symm_apply_apply]
    · rw [edge_id_map, SSet.HomotopyCategory.homMk_id]
      infer_instance
    · rw [edge_id_map]
      exact isEffectiveEpimorphism_of_isIso (Edge.id _) (by
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance)

/-- **Čech nerves of effective epimorphisms to a final object are effective hypercoverings.**
If `f : c ⟶ t` is an effective epimorphism to a final object `t` of `X` and `V` is a Čech nerve
of `f`, then `V.forget` is an effective hypercovering of `X`. -/
theorem isEffectiveHypercovering_of_isCechNerveOf_isFinal {X : SSet.{u}} [X.Quasicategory]
    {c t : X _⦋0⦌} {f : Edge c t} (ht : IsFinal X t) (hf : IsEffectiveEpimorphism f)
    {V : AugmentedSimplicialObjectIn X} (hV : IsCechNerveOf V f) :
    IsEffectiveHypercovering V.forget :=
  ⟨isHypercovering_of_isCechNerveOf_isFinal ht hf hV, V,
    (isSimplicialResolution_iff_isGeometricRealization V).1 (hf.isSimplicialResolution hV),
    by rwa [hV.augmentation]⟩

/-- The constant simplicial object at any final object `t` of `X` is an effective hypercovering. -/
theorem isEffectiveHypercovering_const_of_isFinal {X : SSet.{u}} [X.Quasicategory]
    {t : X _⦋0⦌} (ht : IsFinal X t) :
    IsEffectiveHypercovering (SSet.const t : SimplicialObjectIn X) := by
  let V : AugmentedSimplicialObjectIn X := SSet.const t
  have hCech : IsCechNerveOf V (Edge.id t) := by
    refine ⟨?_, ?_⟩
    · let : (augmentedSimplicialObjectIndex.{u}).Quasicategory :=
        inferInstanceAs (nerve (AsSmall.{u} AugmentedSimplexCategory)ᵒᵖ).Quasicategory
      have hBot : IsPointwiseRightKan (⊥ : ObjectProperty (augmentedSimplicialObjectIndex.{u}).HomotopyCategory) V := by
        intro x
        have hEmpty : ∀ d : SimplexCategoryᵒᵖ,
            IsEmpty ((PointwiseKanExtension.relativeCoLink
              (fullSubcategory augmentedSimplicialObjectIndex.{u} ⊥).ι
              (SSet.yonedaEquiv.symm x)).obj d) := by
          intro d
          refine ⟨fun z ↦ ?_⟩
          exact ((pullback.snd (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x))
            (fullSubcategory augmentedSimplicialObjectIndex.{u} ⊥).ι).app d z).property
            (SimplexCategory.const ⦋0⦌ d.unop 0)
        refine (isLimitDiagram_of_isEmpty hEmpty _).2 ?_
        have hApex : limitConeApex
            (PointwiseKanExtension.inducedRightCommaCone ⊥ V x) = t := by
          rw [limitConeApex, PointwiseKanExtension.inducedRightCommaCone, ← Category.assoc,
            PointwiseKanExtension.coLinkEvaluation_inl, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
            const_app_zero]
        exact hApex.symm ▸ ht
      exact hBot.of_le bot_le
    · change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op t = X.map (SimplexCategory.σ (0 : Fin 1)).op t
      have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) :=
        Subsingleton.elim _ _
      rw [h]
  have hIdEpi : IsEffectiveEpimorphism (Edge.id t) :=
    isEffectiveEpimorphism_of_isIso (Edge.id t) (by rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
  have hForg : V.forget = (SSet.const t : SimplicialObjectIn X) := SSet.comp_const _ _
  rw [← hForg]
  exact isEffectiveHypercovering_of_isCechNerveOf_isFinal ht hIdEpi hCech

end

end HigherToposTheory
