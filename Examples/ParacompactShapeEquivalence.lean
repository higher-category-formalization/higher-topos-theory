module

import HigherToposTheory.Chapter1.SingularEvaluationCounit
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter7.ToposShape.ParacompactShapeEquivalence
import Mathlib.Topology.UnitInterval

/-!
# Examples for HTT Proposition 7.1.6.8 (`ParacompactShapeEquivalence`)

Concrete positive and negative witnesses for
`HigherToposTheory.ToposShape.isShapeEquivalence_sheafGeometricMorphism_iff`:

1. **Non-identity positive test on discrete `Bool`:** swapping the two points (`swapBool : C(Bool, Bool)`)
   induces a shape equivalence `Shv(ULift Bool) ⟶ Shv(ULift Bool)` and a simplicial homotopy
   equivalence on `Map_Top(Bool, |K|)` for every Kan complex `K`.
2. **Non-homeomorphism, non-discrete positive test:** projecting two disjoint intervals onto two
   points (`projIntervalBool : C(I × Bool, Bool)`) is a homotopy equivalence between paracompact
   Hausdorff spaces and therefore induces a shape equivalence.
3. **Negative control on discrete `Bool`:** the constant map `constFalse : C(Bool, Bool)` at
   `false` (whose preimage of `{false}` is `⊤` and of `{true}` is `⊥`) fails injectivity on `π₀`
   at the Kan complex `K = Sing(Bool)`, so `constFalse` is **not** a shape equivalence.
4. **Collapse negative control:** `collapseBool : C(Bool, PUnit)` fails surjectivity on `π₀` at
   `K = Sing(Bool)`, so `collapseBool` is **not** a shape equivalence.
-/

open CategoryTheory ContinuousMap HigherToposTheory HigherToposTheory.ToposShape
  HigherToposTheory.ShapeMappingTests Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (HasSimplicialHomotopyInverse)
open scoped Simplicial unitInterval

namespace Examples.ParacompactShapeEquivalence

noncomputable section

/-! ### 1. Positive non-identity test: swapping points of discrete `Bool` -/

/-- The non-identity involution swapping the two points of discrete `Bool`. -/
def swapBool : C(Bool, Bool) :=
  ⟨Bool.not, continuous_of_discreteTopology⟩

theorem swapBool_ne_id : swapBool ≠ ContinuousMap.id Bool := by
  intro h
  have := congrArg (fun f : C(Bool, Bool) ↦ f false) h
  exact Bool.noConfusion this

/-- `swapBool` is a homotopy equivalence (in fact an involutive homeomorphism). -/
def swapBoolHomotopyEquiv : ContinuousMap.HomotopyEquiv Bool Bool where
  toFun := swapBool
  invFun := swapBool
  left_inv := ⟨by
    have h : swapBool.comp swapBool = ContinuousMap.id Bool := by
      ext b; cases b <;> rfl
    rw [h]
    exact ContinuousMap.Homotopy.refl _⟩
  right_inv := ⟨by
    have h : swapBool.comp swapBool = ContinuousMap.id Bool := by
      ext b; cases b <;> rfl
    rw [h]
    exact ContinuousMap.Homotopy.refl _⟩

/-- Swapping points of `Bool` induces a shape equivalence `Shv(ULift Bool) ⟶ Shv(ULift Bool)`. -/
theorem isShapeEquivalence_swapBool :
    IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{0, 1} swapBool))
      (globalSectionsMorphism (ULift.{1} Bool)) :=
  isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv swapBoolHomotopyEquiv

/-- In particular, `pre swapBool` admits a simplicial homotopy inverse at `Sing(Bool)`. -/
theorem hasSimplicialHomotopyInverse_pre_swapBool_singBool :
    letI : (TopCat.toSSet.obj (TopCat.of Bool)).KanComplex :=
      singularSet_kanComplex (TopCat.of Bool)
    HasSimplicialHomotopyInverse
      (ShapeMappingTests.pre (T := |TopCat.toSSet.obj (TopCat.of Bool)|) swapBool) := by
  let : (TopCat.toSSet.obj (TopCat.of Bool)).KanComplex :=
    singularSet_kanComplex (TopCat.of Bool)
  exact (isShapeEquivalence_sheafGeometricMorphism_iff swapBool).1
    isShapeEquivalence_swapBool (TopCat.toSSet.obj (TopCat.of Bool))

/-! ### 2. Positive non-homeomorphism, non-discrete test: `I × Bool ⟶ Bool` -/

/-- Projection from two disjoint unit intervals `I × Bool` onto `Bool`. -/
def projIntervalBool : C(I × Bool, Bool) :=
  ContinuousMap.snd

/-- Section sending `b ↦ (0, b)`. -/
def inclIntervalBool : C(Bool, I × Bool) :=
  ⟨fun b ↦ (0, b), continuous_const.prodMk continuous_id⟩

/-- `I × Bool ≃ₕ Bool` via straight-line deformation retraction to `{0} × Bool`. -/
def projIntervalBoolHomotopyEquiv : ContinuousMap.HomotopyEquiv (I × Bool) Bool where
  toFun := projIntervalBool
  invFun := inclIntervalBool
  left_inv := ⟨{
    toFun := fun z ↦ (⟨(z.1 : ℝ) * (z.2.1 : ℝ),
      mul_nonneg z.1.2.1 z.2.1.2.1,
      (mul_le_of_le_one_left z.2.1.2.1 z.1.2.2).trans z.2.1.2.2⟩, z.2.2)
    continuous_toFun := by
      refine (Continuous.subtype_mk ?_ _).prodMk (continuous_snd.comp continuous_snd)
      exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))
    map_zero_left := fun z ↦ by
      apply Prod.ext
      · apply Subtype.ext
        change (0 : ℝ) * (z.1 : ℝ) = 0
        ring
      · rfl
    map_one_left := fun z ↦ by
      apply Prod.ext
      · apply Subtype.ext
        change (1 : ℝ) * (z.1 : ℝ) = (z.1 : ℝ)
        ring
      · rfl
  }⟩
  right_inv := ⟨ContinuousMap.Homotopy.refl (ContinuousMap.id Bool)⟩

/-- Projecting `I × Bool → Bool` induces a shape equivalence (both spaces are compact Hausdorff,
hence paracompact Hausdorff). -/
theorem isShapeEquivalence_projIntervalBool :
    IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{0, 1} projIntervalBool))
      (globalSectionsMorphism (ULift.{1} Bool)) :=
  isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv projIntervalBoolHomotopyEquiv

/-! ### 3. Negative controls tested against the Kan complex `K = Sing(Bool)` -/

/-- The Kan complex `Sing(Bool)`. -/
abbrev singBool : SSet.{0} := TopCat.toSSet.obj (TopCat.of Bool)

/-- Continuous embedding of `Bool` into `|Sing(Bool)|` via realized `0`-simplices. -/
def boolToRealizedSingBool : C(Bool, |singBool|) :=
  ⟨fun b ↦ realizedVertex (TopCat.toSSetObj₀Equiv.symm b), continuous_of_discreteTopology⟩

/-- The evaluation counit `|Sing(Bool)| ⟶ Bool` retracts `boolToRealizedSingBool`. -/
theorem counit_boolToRealizedSingBool (b : Bool) :
    (sSetTopAdj.counit.app (TopCat.of Bool)) (boolToRealizedSingBool b) = b := by
  let x : TopCat.of Bool := b
  exact (singularEvaluationCounit_realizedVertex (X := TopCat.of Bool)
    (TopCat.toSSetObj₀Equiv.symm x)).trans
    (TopCat.toSSetObj₀Equiv.apply_symm_apply x)

/-- A continuous path in `|Sing(Bool)|` has the same evaluation-counit image at both endpoints. -/
private theorem counit_eq_of_homotopic {A : Type} [TopologicalSpace A]
    {f g : C(A, |singBool|)} (h : f.Homotopic g) (a : A) :
    (sSetTopAdj.counit.app (TopCat.of Bool)) (f a) =
      (sSetTopAdj.counit.app (TopCat.of Bool)) (g a) := by
  obtain ⟨H⟩ := h
  let γ : I → Bool := fun t ↦ (sSetTopAdj.counit.app (TopCat.of Bool)) (H (t, a))
  have hγ : Continuous γ :=
    (sSetTopAdj.counit.app (TopCat.of Bool)).hom.continuous.comp
      (H.continuous.comp (continuous_id.prodMk continuous_const))
  have hconst : γ 1 = γ 0 :=
    IsPreconnected.constant isPreconnected_univ hγ.continuousOn trivial trivial
  simpa only [γ, H.apply_zero, H.apply_one] using hconst.symm

/-- Constant map `Bool → Bool` at `false` (preimage of `{false}` is `⊤`, of `{true}` is `⊥`). -/
def constFalse : C(Bool, Bool) :=
  ContinuousMap.const Bool false

/-- `constFalse` fails injectivity on `π₀ (Map_Top(Bool, |Sing(Bool)|))`, hence is **not** a
shape equivalence. -/
theorem not_isShapeEquivalence_constFalse :
    ¬ IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{0, 1} constFalse))
      (globalSectionsMorphism (ULift.{1} Bool)) := by
  intro hEq
  let : singBool.KanComplex := singularSet_kanComplex (TopCat.of Bool)
  have hInj := (bijective_mapπ₀_pre_of_isShapeEquivalence constFalse hEq singBool).1
  let f₁ : C(Bool, |singBool|) := boolToRealizedSingBool
  let f₂ : C(Bool, |singBool|) := ContinuousMap.const Bool (boolToRealizedSingBool false)
  have hPreEq : SSet.mapπ₀ (ShapeMappingTests.pre (T := |singBool|) constFalse)
        (π₀.mk (vertex f₁)) =
      SSet.mapπ₀ (ShapeMappingTests.pre (T := |singBool|) constFalse)
        (π₀.mk (vertex f₂)) := by
    rw [pre_vertex, pre_vertex, vertex_iff]
    have hcomp : f₁.comp constFalse = f₂.comp constFalse := by
      ext b; rfl
    rw [hcomp]
  have hHt : f₁.Homotopic f₂ := (vertex_iff f₁ f₂).mp (hInj hPreEq)
  have hEval := counit_eq_of_homotopic hHt true
  rw [show f₁ true = boolToRealizedSingBool true from rfl,
    show f₂ true = boolToRealizedSingBool false from rfl,
    counit_boolToRealizedSingBool true, counit_boolToRealizedSingBool false] at hEval
  exact Bool.noConfusion hEval

/-- Collapse map `Bool → PUnit`. -/
def collapseBool : C(Bool, PUnit.{1}) :=
  ContinuousMap.const Bool PUnit.unit

/-- `collapseBool : Bool → PUnit` fails surjectivity on `π₀ (Map_Top(·, |Sing(Bool)|))`, hence is
**not** a shape equivalence. -/
theorem not_isShapeEquivalence_collapseBool :
    ¬ IsShapeEquivalence (sheafGeometricMorphism (uliftContinuousMap.{0, 1} collapseBool))
      (globalSectionsMorphism (ULift.{1} PUnit.{1})) := by
  intro hEq
  let : singBool.KanComplex := singularSet_kanComplex (TopCat.of Bool)
  have hSurj := (bijective_mapπ₀_pre_of_isShapeEquivalence collapseBool hEq singBool).2
  obtain ⟨c, hc⟩ := hSurj (π₀.mk (vertex boolToRealizedSingBool))
  obtain ⟨g, rfl⟩ := vertex_surj c
  have hHt : (g.comp collapseBool).Homotopic boolToRealizedSingBool := (vertex_iff _ _).mp hc
  have hTrue := counit_eq_of_homotopic hHt true
  have hFalse := counit_eq_of_homotopic hHt false
  rw [counit_boolToRealizedSingBool true] at hTrue
  rw [counit_boolToRealizedSingBool false] at hFalse
  have hSame : (g.comp collapseBool) true = (g.comp collapseBool) false := rfl
  rw [hSame] at hTrue
  exact Bool.noConfusion (hTrue.symm.trans hFalse)

end

end Examples.ParacompactShapeEquivalence
