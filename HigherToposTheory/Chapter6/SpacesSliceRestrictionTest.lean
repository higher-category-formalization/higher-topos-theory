module

public import HigherToposTheory.Chapter6.SpacesSliceBoundaryTest
public import HigherToposTheory.Chapter6.SpacesSliceHomotopyGroups
public import HigherToposTheory.Chapter3.LeftFibrationCotensor
import all HigherToposTheory.Chapter6.UniversalColimits
import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The mapping test for restriction of relative function spaces

In the spaces case of HTT Corollary 6.5.1.14, the test needed for the `k`th
homotopy group (Definition 6.5.1.1) is at truncation level zero. When `k < n`,
the Leibniz restriction along a vertex of the `k`-sphere lifts against both
`∂Δ[0]` and `∂Δ[1]`: the corresponding pushout products have target dimension
at most `k+1`. This gives the strict test for every base change of restriction,
independently of recognition of the sphere cotensor as a limit.
-/

public section

noncomputable section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.RealizationConnectivity
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.SpacesSliceMapping

variable {X Y : SSet.{u}} (q : X ⟶ Y) (n : ℕ)

/-- Restricting a relative function space on a `k`-dimensional domain loses
at most `k` degrees of boundary lifting, even after arbitrary base change. -/
theorem hasLiftingProperty_boundary_restriction
    (hq : ∀ m, m ≤ n → HasLiftingProperty (boundary m).ι q)
    {J K : SSet.{u}} (k : ℕ) [K.HasDimensionLT (k + 1)] (i : J ⟶ K) [Mono i]
    (P : internalHom.PullbackObjObj i q) {T B : SSet.{u}} {e : T ⟶ B}
    {a : T ⟶ (homObj K).obj X} {b : B ⟶ P.pt} (sq : IsPullback a e P.π b)
    (m : ℕ) (hm : k + m ≤ n) : HasLiftingProperty (boundary m).ι e := by
  let L := MorphismProperty.ofHoms (fun _ : Unit ↦ (boundary.{u} m).ι)
  have h : L.rlp P.π := by
    rintro _ _ _ ⟨⟨⟩⟩
    let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i (boundary.{u} m).ι
    apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
    let : Mono Q.ι := SSet.mono_pushoutProduct Q
    let : (((curriedTensor SSet.{u}).obj K).obj Δ[m]).HasDimensionLT (n + 1) :=
      SSet.hasDimensionLT_prod K Δ[m] (k + 1) (m + 1) (n + 1) (by omega)
    exact hasLiftingProperty_of_boundary_of_dimension q n Q.ι (n + 1) le_rfl hq
  exact L.rlp.of_isPullback sq h _ (MorphismProperty.ofHoms.mk ())

/-- The zero-truncated mapping test for a base change of evaluation at any
vertex of `∂Δ[k+1]`. The hypothesis concerns the original map `f`; `q` is
any Kan fibration replacement over its codomain. -/
theorem sphereRestriction_slicePrecomp_weak [Fibration q] [Y.KanComplex]
    {A : SSet.{u}} [A.KanComplex] (f : A ⟶ Y) (j : A ⟶ X)
    (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (k : ℕ) (hk : k < n) (i : (Δ[0] : SSet.{u}) ⟶ ∂Δ[k + 1])
    (P : internalHom.PullbackObjObj i q) {T B : SSet.{u}} (e : T ⟶ B)
    {a : T ⟶ (homObj (∂Δ[k + 1] : SSet.{u})).obj X} {b : B ⟶ P.pt}
    (sq : IsPullback a e P.π b)
    {D : SSet.{u}} (p : D ⟶ B) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsHomotopyTruncated 0 (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p e (𝟙 B) e (Category.comp_id e)) := by
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from i
  have hq := (hasFinalRelativeTruncation_iff_boundary q n f j hj hf).1 h
  apply slicePrecomp_weak_of_boundary e 1 _ p (by simpa using hp)
  intro m hm
  exact hasLiftingProperty_boundary_restriction q n hq k i P sq m (by omega)

open CartesianMonoidalCategory (lift snd)

private theorem isIso_constPoint (Z : SSet.{u}) :
    IsIso (curry (snd (Δ[0] : SSet.{u}) Z)) := by
  have h : (pointIhomIso Z).inv = curry (snd (Δ[0] : SSet.{u}) Z) := by
    apply (cancel_mono (pointIhomIso Z).hom).1
    rw [Iso.inv_hom_id]
    change 𝟙 Z = lift (stdSimplex.isTerminalObj₀.from Z) (𝟙 Z) ≫ uncurry (curry (snd _ Z))
    rw [uncurry_curry, CartesianMonoidalCategory.lift_snd]
  rw [← h]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- The evaluation of the universal family in the relative power is a base
change of Leibniz restriction. The bottom map pairs the given point of `X`
with the constant family at its image in `Y`. -/
theorem isPullback_relativeEvaluation {K : SSet.{u}} (v : K _⦋0⦌)
    (P : internalHom.PullbackObjObj (SSet.const v : (Δ[0] : SSet.{u}) ⟶ K) q)
    (e : leftFibrationCotensor q K ⟶ X)
    (he : e = lift (SSet.const v) (𝟙 _) ≫ uncurry
      (pullback.fst ((ihom K).map q) (curry (snd K Y)))) :
    ∃ b : X ⟶ P.pt, IsPullback (pullback.fst _ _) e P.π b := by
  have ho : e ≫ q = leftFibrationCotensorProjection q K := by
    rw [he, Category.assoc, ← uncurry_natural_right, pullback.condition,
      uncurry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
      CartesianMonoidalCategory.lift_snd_assoc, Category.id_comp]
  let i : (Δ[0] : SSet.{u}) ⟶ K := SSet.const v
  have hn : curry (snd Δ[0] X) ≫ (ihom Δ[0]).map q = q ≫ curry (snd Δ[0] Y) := by
    rw [← curry_natural_left, CartesianMonoidalCategory.whiskerLeft_snd, curry_natural_right]
  have hr : curry (snd K Y) ≫ (pre i).app Y = curry (snd Δ[0] Y) := by
    rw [curry_pre_app, CartesianMonoidalCategory.whiskerRight_snd]
  have w : curry (snd Δ[0] X) ≫ (ihom Δ[0]).map q = (q ≫ curry (snd K Y)) ≫ (pre i).app Y := by
    rw [Category.assoc, hr, hn]
  let b := P.isPullback.lift _ _ w
  have hb₁ : b ≫ P.fst = curry (snd Δ[0] X) := P.isPullback.lift_fst _ _ _
  have hb₂ : b ≫ P.snd = q ≫ curry (snd K Y) := P.isPullback.lift_snd _ _ _
  have hbot : IsPullback b q P.snd (curry (snd K Y)) := by
    refine IsPullback.of_right (h₁₂ := P.fst) (h₂₂ := (pre i).app Y)
      (v₁₃ := (ihom Δ[0]).map q) ?_ hb₂ P.isPullback
    rw [hb₁, hr]
    let := isIso_constPoint X
    let := isIso_constPoint Y
    exact IsPullback.of_horiz_isIso (fst := curry (snd Δ[0] X)) (g := curry (snd Δ[0] Y)) ⟨hn⟩
  refine ⟨b, IsPullback.of_bot ?_ ?_ hbot⟩
  · rw [ho, P.π_snd]
    exact IsPullback.of_hasPullback _ _
  · apply P.isPullback.hom_ext
    · rw [Category.assoc, Category.assoc, P.π_fst, hb₁]
      change pullback.fst _ _ ≫ (pre i).app X = _
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry,
        CartesianMonoidalCategory.whiskerLeft_snd, he, ← Category.assoc]
      congr 1
    · rw [Category.assoc, Category.assoc, P.π_snd, hb₂, ← Category.assoc, ho]
      exact pullback.condition

/-- Evaluation of the relative `k`-sphere power at its last vertex has final
relative zero-truncation. The formula for `e` uses the first projection of
the actual pullback, not an equivalence class of maps. -/
theorem sphereEvaluation_hasFinalRelativeTruncation [Fibration q] [Y.KanComplex] [X.KanComplex]
    {A : SSet.{u}} [A.KanComplex] (f : A ⟶ Y) (j : A ⟶ X)
    (hj : simplicialGeometricWeakEquivalences j) (hf : j ≫ q = f)
    (h : HasFinalRelativeTruncation ((n : ℤ) - 1) (spacesEdge f))
    (k : ℕ) (hk : k < n) [(leftFibrationCotensor q ∂Δ[k + 1]).KanComplex]
    (e : leftFibrationCotensor q ∂Δ[k + 1] ⟶ X)
    (he : e = lift (SSet.const (boundaryLastVertex k)) (𝟙 _) ≫ uncurry
      (pullback.fst ((ihom (∂Δ[k + 1] : SSet.{u})).map q) (curry (snd (∂Δ[k + 1] : SSet.{u}) Y)))) :
    HasFinalRelativeTruncation 0 (spacesEdge e) := by
  let i : (Δ[0] : SSet.{u}) ⟶ ∂Δ[k + 1] := SSet.const (boundaryLastVertex k)
  let P := Functor.PullbackObjObj.ofHasPullback internalHom i q
  obtain ⟨_, sq⟩ := isPullback_relativeEvaluation q (boundaryLastVertex k) P e he
  apply hasFinalRelativeTruncation_spacesEdge
  exact fun p _ hp ↦ sphereRestriction_slicePrecomp_weak q n f j hj hf h k hk i P e sq p hp

end HigherToposTheory.SpacesSliceMapping
