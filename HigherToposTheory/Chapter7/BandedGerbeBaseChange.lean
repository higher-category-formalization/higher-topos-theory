module

public import HigherToposTheory.Chapter6.GeometricMorphismTruncation
public import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
public import HigherToposTheory.Chapter6.SliceGeometricMorphism
public import HigherToposTheory.Chapter6.SphereEvaluationFunctors
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInverseImage
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
public import HigherToposTheory.Chapter7.BandedGerbeLemma
public import HigherToposTheory.Chapter7.SlicePullbackFunctors

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.InverseImageFunctors
import HigherToposTheory.Chapter6.LeftExactDetection
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.BandedGerbeSliceDescent
import HigherToposTheory.Chapter7.EckmannHiltonGroupObjects
import HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
import all HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces

/-!
# Base change of gerbe bandings and Eilenberg–Mac Lane structures along geometric morphisms

This module provides the geometric-morphism and slice-pullback base-change infrastructure needed
to apply [HTT Lemma 7.2.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=750) inside a
slice `∞`-topos `X_{/S}` for
[HTT Lemma 7.2.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=751) (April 9, 2017,
printed pp. 733–734):

1. **Section 1 (`GeometricMorphismPreservation`)** — inverse image functors `φ.inverseImage` of
   any geometric morphism `φ : X' ⟶ Y'` preserve final objects, `(m + 1)`-gerbes, finite products
   on homotopy categories and slices, discrete commutative group objects
   `CommGrp (discreteObjectsCategory _)`, and `grpObjOfDiscreteIso`.
2. **Section 2 (`ConstantSliceAndBandingBaseChange`)** — canonical group-object isomorphism
   `pullbackConstantSliceIso : P.functor (y × A) ≅ z × A` in `h(X_{/z})`, transport of
   `SphereHomotopyGroupData`, `GerbeBanding`, and basepoint-fibre isomorphisms `iso_u` along any
   geometric morphism `φ : X' ⟶ Y'`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.CohomologyProductFunctoriality
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint arrowVertexOfEdge boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.BandedGerbeBaseChange

noncomputable section

/-! ### Private Cartesian-monoidal group-hom helpers -/

section MonHelpers

private theorem isMonHom_of_comp_mul {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M N : C} [GrpObj M] [GrpObj N] (f : M ⟶ N)
    (hmul : ∀ {W : C} (a b : W ⟶ M), (a * b) ≫ f = (a ≫ f) * (b ≫ f)) :
    IsMonHom f where
  mul_hom := by
    have h := hmul (fst M M) (snd M M)
    rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp,
      show lift (fst M M ≫ f) (snd M M ≫ f) = f ⊗ₘ f by
        apply CartesianMonoidalCategory.hom_ext <;> simp] at h
    exact h
  one_hom := by
    have h1 : (η[M] ≫ f) * (η[M] ≫ f) = η[M] ≫ f := by
      rw [← hmul η[M] η[M]]
      congr 1
      rw [Hom.mul_def]
      have hlift : lift η[M] η[M] = (λ_ (𝟙_ C)).inv ≫ (η[M] ⊗ₘ η[M]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hlift, Category.assoc]
      have h2 : (η[M] ⊗ₘ η[M]) ≫ μ[M] = (λ_ (𝟙_ C)).hom ≫ η[M] := by
        rw [tensorHom_def', Category.assoc, MonObj.one_mul]
        simp
      rw [h2, Iso.inv_hom_id_assoc]
    have h2 : (η[M] ≫ f) * (η[M] ≫ f) = (η[M] ≫ f) * (1 : 𝟙_ C ⟶ N) := h1.trans (mul_one _).symm
    have h3 := mul_left_cancel h2
    exact h3.trans (by
      change toUnit (𝟙_ C) ≫ η[N] = η[N]
      rw [toUnit_unique (toUnit (𝟙_ C)) (𝟙 (𝟙_ C)), Category.id_comp])

private theorem functor_map_mul_of_preservesFiniteProducts {C D : Type*} [Category* C]
    [Category* D] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [PreservesFiniteProducts F]
    {M : C} [MonObj M] {W : C} (a b : W ⟶ M) :
    letI : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
    letI := F.monObjObj M
    F.map (a * b) = F.map a * F.map b := by
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : MonObj (F.obj M) := F.monObjObj M
  rw [Hom.mul_def, Hom.mul_def, F.map_comp]
  change F.map (lift a b) ≫ F.map μ[M] = lift (F.map a) (F.map b) ≫ Functor.LaxMonoidal.μ F M M ≫ F.map μ[M]
  rw [← Category.assoc]
  congr 1
  have hLim := isLimitOfPreserves F (tensorProductIsBinaryProduct M M)
  refine hLim.hom_ext fun j ↦ ?_
  rcases j with ⟨_ | _⟩
  · change F.map (lift a b) ≫ F.map (fst M M) =
      (lift (F.map a) (F.map b) ≫ Functor.LaxMonoidal.μ F M M) ≫ F.map (fst M M)
    rw [← F.map_comp, lift_fst, Category.assoc, Functor.Monoidal.μ_fst, lift_fst]
  · change F.map (lift a b) ≫ F.map (snd M M) =
      (lift (F.map a) (F.map b) ≫ Functor.LaxMonoidal.μ F M M) ≫ F.map (snd M M)
    rw [← F.map_comp, lift_snd, Category.assoc, Functor.Monoidal.μ_snd, lift_snd]

private theorem isMonHom_natTrans_app_of_monoidal {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    {E E' : C ⥤ D} [E.Monoidal] [E'.Monoidal] (σ : E ⟶ E') (M : C) [MonObj M] :
    letI := E.monObjObj M
    letI := E'.monObjObj M
    IsMonHom (σ.app M) :=
  ((Functor.mapMonNatTrans σ).app (Mon.mk M)).isMonHom_hom

private theorem isMonHom_eqToHom {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {M N : C} [MonObj M] [MonObj N] (h : M = N)
    (hmon : HEq (inferInstance : MonObj M) (inferInstance : MonObj N)) :
    IsMonHom (eqToHom h) := by
  subst h
  cases hmon
  rw [eqToHom_refl]
  infer_instance

private theorem isMonHom_id_to_comp_monObjObj {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [CartesianMonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal]
    (M : C) [MonObj M] :
    @IsMonHom _ _ _ (G.obj (F.obj M)) ((F ⋙ G).obj M)
      (@Functor.monObjObj _ _ _ _ _ _ G _ (F.obj M) (F.monObjObj M))
      ((F ⋙ G).monObjObj M)
      (𝟙 (G.obj (F.obj M))) :=
  @IsMonHom.mk _ _ _ _ _ (@Functor.monObjObj _ _ _ _ _ _ G _ (F.obj M) (F.monObjObj M))
    ((F ⋙ G).monObjObj M) (𝟙 (G.obj (F.obj M)))
    (by
      change (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[M])) ≫ 𝟙 _ =
        (Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F)) ≫ G.map (F.map η[M])
      rw [Category.comp_id, G.map_comp, Category.assoc])
    (by
      change (Functor.LaxMonoidal.μ G (F.obj M) (F.obj M) ≫
          G.map (Functor.LaxMonoidal.μ F M M ≫ F.map μ[M])) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫
          (Functor.LaxMonoidal.μ G (F.obj M) (F.obj M) ≫ G.map (Functor.LaxMonoidal.μ F M M)) ≫
          G.map (F.map μ[M])
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, G.map_comp,
        Category.assoc])

private theorem isMonHom_id_from_comp_monObjObj {C D E : Type*} [Category* C] [Category* D]
    [Category* E] [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [CartesianMonoidalCategory E] (F : C ⥤ D) (G : D ⥤ E) [F.Monoidal] [G.Monoidal]
    (M : C) [MonObj M] :
    @IsMonHom _ _ _ ((F ⋙ G).obj M) (G.obj (F.obj M))
      ((F ⋙ G).monObjObj M)
      (@Functor.monObjObj _ _ _ _ _ _ G _ (F.obj M) (F.monObjObj M))
      (𝟙 (G.obj (F.obj M))) :=
  @IsMonHom.mk _ _ _ _ _ ((F ⋙ G).monObjObj M)
    (@Functor.monObjObj _ _ _ _ _ _ G _ (F.obj M) (F.monObjObj M)) (𝟙 (G.obj (F.obj M)))
    (by
      change ((Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F)) ≫ G.map (F.map η[M])) ≫ 𝟙 _ =
        Functor.LaxMonoidal.ε G ≫ G.map (Functor.LaxMonoidal.ε F ≫ F.map η[M])
      rw [Category.comp_id, G.map_comp, Category.assoc])
    (by
      change ((Functor.LaxMonoidal.μ G (F.obj M) (F.obj M) ≫ G.map (Functor.LaxMonoidal.μ F M M)) ≫
          G.map (F.map μ[M])) ≫ 𝟙 _ =
        (𝟙 _ ⊗ₘ 𝟙 _) ≫ Functor.LaxMonoidal.μ G (F.obj M) (F.obj M) ≫
          G.map (Functor.LaxMonoidal.μ F M M ≫ F.map μ[M])
      rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp, G.map_comp,
        Category.assoc])

private theorem homMk_map_ofEq_left {Y X : SSet.{u}} [Y.Quasicategory] [X.Quasicategory]
    (F : Y ⟶ X) {a b : Y _⦋0⦌} {p' : X _⦋0⦌} (hp : F.app (op ⦋0⦌) a = p') (e : Edge a b) :
    homMk ((e.map F).ofEq hp rfl) ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk F b).symm =
    eqToHom ((congrArg HomotopyCategory.mk hp.symm).trans (SSet.mapHomotopyCategory_obj_mk F a).symm) ≫
      (SSet.mapHomotopyCategory F).map (homMk e) := by
  subst hp
  have h1 : homMk (e.map F) ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk F b).symm =
      eqToHom (SSet.mapHomotopyCategory_obj_mk F a).symm ≫ (SSet.mapHomotopyCategory F).map (homMk e) := by
    change homMk (e.map F) ≫ 𝟙 _ = 𝟙 _ ≫ homMk (e.map F)
    rw [Category.comp_id, Category.id_comp]
  exact h1

private theorem functor_monObjObj_mul_def {C D : Type*} [Category* C] [Category* D]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] {M : C} [MonObj M] {W : D} (a b : W ⟶ F.obj M) :
    letI := F.monObjObj M
    a * b = lift a b ≫ Functor.LaxMonoidal.μ F M M ≫ F.map μ[M] := by
  let := F.monObjObj M
  exact Hom.mul_def a b

private theorem constantSliceRepresentableEquiv_eq {X : SSet.{u}} [X.Quasicategory] {y A : X _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy)
    (W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory)
    (α : W ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) :
    constantSliceRepresentableEquiv hqy hlimy hy₁ hy₂ W α =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map α ≫
        eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
          (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫
        homMk πy₂ := by
  rw [constantSliceRepresentableEquiv_apply]

private theorem constantSliceGrpObj_mul_comp_eq {X : SSet.{u}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory] {y A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qy : simplicialJoin (Δ[0] : SSet.{u}) (twoPoints : SSet.{u}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qy)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory]
    {W : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory}
    (α β : W ⟶ HomotopyCategory.mk (overcategoryVertex πy₁)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map (α * β) ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫ homMk πy₂ =
    ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map α ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫ homMk πy₂) *
    ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map β ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫ homMk πy₂) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  exact constantSliceGrpObj_mul_comp hqy hlimy hy₁ hy₂ α β

end MonHelpers

/-! ## Section 1: Geometric-morphism preservation of gerbes, products, and discrete `CommGrp` -/

section GeometricMorphismPreservation

variable {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
  (φ : GeometricMorphism.{u, u + 1} X Y)

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The inverse image functor of a geometric morphism preserves final objects. -/
theorem isFinal_inverseImage {t : Y _⦋0⦌} (ht : IsFinal Y t) :
    IsFinal X (φ.inverseImage.app (op ⦋0⦌) t) :=
  (IsInverseImageFunctor.of_geometricMorphism φ).isFinal ht

omit [X.Quasicategory] [Y.Quasicategory] in
/-- The inverse image functor of a geometric morphism preserves `k`-gerbes for all `k : ℕ`. -/
theorem isGerbe_inverseImage {k : ℕ} {y : Y _⦋0⦌} (hy : IsGerbe k y) :
    IsGerbe k (φ.inverseImage.app (op ⦋0⦌) y) := by
  rw [isGerbe_iff] at hy ⊢
  refine ⟨φ.isTruncatedObject_inverseImage (k : ℤ) y hy.1, ?_⟩
  obtain ⟨t, f, ht, hf⟩ := (isNConnectiveObject_iff_exists).1 hy.2
  refine (isNConnectiveObject_iff_exists).2
    ⟨φ.inverseImage.app (op ⦋0⦌) t, f.map φ.inverseImage, isFinal_inverseImage φ ht, ?_⟩
  exact φ.targetTopos.connectivityAmbient.isNConnective_map_of_isLeftExact
    φ.sourceTopos.connectivityAmbient φ.leftExact
    (fun _ _ _ he ↦ φ.adjunction.isEffectiveEpimorphism_map φ.leftExact he) k hf

/-- The homotopy-category functor `mapHomotopyCategory φ.inverseImage` preserves finite products. -/
theorem preservesFiniteProducts_inverseImage :
    PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) := by
  refine preservesFiniteProducts_mapHomotopyCategory φ.inverseImage fun A _ d ↦ ?_
  have hfin : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ := φ.targetTopos.connectivityAmbient.exists_isLimitDiagram
    (nerve (Discrete A)) d
  exact ⟨q, hq, hlim, φ.leftExact.isLimitDiagram_postcomp hfin hlim⟩

/-- The induced slice functor `mapHomotopyCategory (pointSliceMap φ.inverseImage y)` preserves
finite products. -/
theorem preservesFiniteProducts_pointSliceMap_inverseImage (y : Y _⦋0⦌) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    PreservesFiniteProducts (SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  refine preservesFiniteProducts_mapHomotopyCategory (pointSliceMap φ.inverseImage y) fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ :=
    φ.targetTopos.connectivityAmbient.exists_isLimitDiagram_overcategory y (nerve (Discrete A)) d
  have hlim' : IsLimitDiagram (q ≫ pointSliceMap φ.inverseImage y) :=
    isLimitDiagram_comp_pointSliceMap φ.inverseImage y hlim fun r hr ↦
      φ.leftExact.isLimitDiagram_postcomp (finite_rightCone (nerve (Discrete A))) hr
  exact ⟨q, hq, hlim, hlim'⟩

/-- The simplicial map `τ≤0 Y ⟶ τ≤0 X` induced by `φ.inverseImage`. -/
@[expose] def discreteInverseImageMap :
    (truncatedObjects 0 Y : SSet.{u + 1}) ⟶ (truncatedObjects 0 X : SSet.{u + 1}) :=
  truncatedObjectsMap φ.inverseImage 0 (φ.isTruncatedObject_inverseImage 0)

/-- The homotopy-category functor `Disc(Y) ⥤ Disc(X)` induced by `φ.inverseImage`. -/
@[expose] def discreteInverseImageFunctor :
    discreteObjectsCategory Y ⥤ discreteObjectsCategory X :=
  SSet.mapHomotopyCategory (discreteInverseImageMap φ)

omit [X.Quasicategory] [Y.Quasicategory] in
theorem discreteInverseImageMap_comp_ι :
    discreteInverseImageMap φ ≫ (truncatedObjects 0 X).ι =
      (truncatedObjects 0 Y).ι ≫ φ.inverseImage :=
  truncatedObjectsMap_ι φ.inverseImage 0 (φ.isTruncatedObject_inverseImage 0)

/-- `discreteInverseImageFunctor φ : Disc(Y) ⥤ Disc(X)` preserves finite products. -/
theorem preservesFiniteProducts_discreteInverseImageFunctor :
    PreservesFiniteProducts (discreteInverseImageFunctor φ) := by
  let : (truncatedObjects 0 Y : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  let : (truncatedObjects 0 X : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  refine preservesFiniteProducts_mapHomotopyCategory (discreteInverseImageMap φ) fun A _ d ↦ ?_
  have hfin : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨qY, hqY, hlimY⟩ := φ.targetTopos.connectivityAmbient.exists_isLimitDiagram
    (nerve (Discrete A)) (d ≫ (truncatedObjects 0 Y).ι)
  have hrRange : Subcomplex.range qY ≤ truncatedObjects 0 Y :=
    hlimY.range_le_truncatedObjects fun v ↦ by
      rw [hqY]
      exact (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) v).property
  let q : simplicialJoin (Δ[0] : SSet.{u + 1}) (nerve (Discrete A)) ⟶
      (truncatedObjects 0 Y : SSet.{u + 1}) :=
    Subcomplex.lift qY hrRange
  have hqι : q ≫ (truncatedObjects 0 Y).ι = qY := Subcomplex.lift_ι qY hrRange
  have hq_base : simplicialJoinInr _ _ ≫ q = d := by
    apply (cancel_mono (truncatedObjects 0 Y).ι).1
    rw [Category.assoc, hqι, hqY]
  have hq_lim : IsLimitDiagram q :=
    (isLimitDiagram_truncatedObjects_zero_ι_iff φ.targetTopos q).1 (hqι.symm ▸ hlimY)
  have hq'_lim : IsLimitDiagram (q ≫ discreteInverseImageMap φ) := by
    refine (isLimitDiagram_truncatedObjects_zero_ι_iff φ.sourceTopos _).1 ?_
    rw [Category.assoc, discreteInverseImageMap_comp_ι φ, ← Category.assoc, hqι]
    exact φ.leftExact.isLimitDiagram_postcomp hfin hlimY
  exact ⟨q, hq_base, hq_lim, hq'_lim⟩

/-- Pullback of a discrete commutative group object `A_comm : CommGrp (Disc Y)` along a geometric
morphism `φ : X ⟶ Y`. -/
@[expose] def commGrpInverseImage
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (discreteObjectsCategory Y)]
    [BraidedCategory (discreteObjectsCategory Y)]
    (A_comm : CommGrp (discreteObjectsCategory Y)) :
    CommGrp (discreteObjectsCategory X) := by
  let F := discreteInverseImageFunctor φ
  let : PreservesFiniteProducts F := preservesFiniteProducts_discreteInverseImageFunctor φ
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F
  let : GrpObj (F.obj A_comm.X) := F.grpObjObj
  have hcomm : IsCommMonObj (F.obj A_comm.X) := by
    refine ⟨?_⟩
    have hbrX : (β_ (F.obj A_comm.X) (F.obj A_comm.X)).hom =
        lift (snd (F.obj A_comm.X) (F.obj A_comm.X)) (fst (F.obj A_comm.X) (F.obj A_comm.X)) := by
      cases Subsingleton.elim (inferInstance : BraidedCategory (discreteObjectsCategory X))
        BraidedCategory.ofCartesianMonoidalCategory
      rfl
    have hbrY : (β_ A_comm.X A_comm.X).hom = lift (snd A_comm.X A_comm.X) (fst A_comm.X A_comm.X) := by
      cases Subsingleton.elim (inferInstance : BraidedCategory (discreteObjectsCategory Y))
        BraidedCategory.ofCartesianMonoidalCategory
      rfl
    have hbr_mu : (β_ (F.obj A_comm.X) (F.obj A_comm.X)).hom ≫
        Functor.LaxMonoidal.μ F A_comm.X A_comm.X =
        Functor.LaxMonoidal.μ F A_comm.X A_comm.X ≫ F.map (β_ A_comm.X A_comm.X).hom := by
      have hLim := isLimitOfPreserves F (tensorProductIsBinaryProduct A_comm.X A_comm.X)
      refine hLim.hom_ext fun j ↦ ?_
      rcases j with ⟨_ | _⟩
      · change ((β_ (F.obj A_comm.X) (F.obj A_comm.X)).hom ≫
            Functor.LaxMonoidal.μ F A_comm.X A_comm.X) ≫ F.map (fst A_comm.X A_comm.X) =
          (Functor.LaxMonoidal.μ F A_comm.X A_comm.X ≫ F.map (β_ A_comm.X A_comm.X).hom) ≫
            F.map (fst A_comm.X A_comm.X)
        rw [Category.assoc, Functor.Monoidal.μ_fst, hbrX, lift_fst,
          Category.assoc, ← F.map_comp, hbrY, lift_fst, Functor.Monoidal.μ_snd]
      · change ((β_ (F.obj A_comm.X) (F.obj A_comm.X)).hom ≫
            Functor.LaxMonoidal.μ F A_comm.X A_comm.X) ≫ F.map (snd A_comm.X A_comm.X) =
          (Functor.LaxMonoidal.μ F A_comm.X A_comm.X ≫ F.map (β_ A_comm.X A_comm.X).hom) ≫
            F.map (snd A_comm.X A_comm.X)
        rw [Category.assoc, Functor.Monoidal.μ_snd, hbrX, lift_snd,
          Category.assoc, ← F.map_comp, hbrY, lift_snd, Functor.Monoidal.μ_fst]
    change (β_ (F.obj A_comm.X) (F.obj A_comm.X)).hom ≫
        Functor.LaxMonoidal.μ F A_comm.X A_comm.X ≫ F.map μ[A_comm.X] =
      Functor.LaxMonoidal.μ F A_comm.X A_comm.X ≫ F.map μ[A_comm.X]
    rw [← Category.assoc, hbr_mu, Category.assoc, ← F.map_comp, IsCommMonObj.mul_comm]
  exact CommGrp.mk (F.obj A_comm.X)

theorem commGrpInverseImage_X
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (discreteObjectsCategory Y)]
    [BraidedCategory (discreteObjectsCategory Y)]
    (A_comm : CommGrp (discreteObjectsCategory Y)) :
    (commGrpInverseImage φ A_comm).X = (discreteInverseImageFunctor φ).obj A_comm.X := rfl

omit [X.Quasicategory] [Y.Quasicategory] in
theorem discreteInverseImageMap_app_val (A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌) :
    ((discreteInverseImageMap φ).app (op ⦋0⦌) A).val = φ.inverseImage.app (op ⦋0⦌) A.val := by
  have h := ConcreteCategory.congr_hom (congr_app (discreteInverseImageMap_comp_ι φ) (op ⦋0⦌)) A
  exact h

/-- Compatibility of `grpObjOfDiscreteIso` with `φ.inverseImage`: the underlying object equality
`φ.inverseImage (A.val) = (discreteInverseImageMap φ A).val` is a group homomorphism from
`(mapHomotopyCategory φ.inverseImage).grpObjObj` to `grpObjOfDiscreteIso` of `commGrpInverseImage`. -/
theorem isMonHom_grpObjOfDiscreteIso_inverseImage
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory Y.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory (discreteObjectsCategory Y)]
    [BraidedCategory (discreteObjectsCategory Y)]
    (A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory Y))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A) :
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
      preservesFiniteProducts_inverseImage φ
    letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := grpObjOfDiscreteIso φ.targetTopos A A_comm.toGrp U_A_iso
    letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
    let A_X : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
      (discreteInverseImageMap φ).app (op ⦋0⦌) A
    let A_X_comm : CommGrp (discreteObjectsCategory X) := commGrpInverseImage φ A_comm
    let U_AX_iso : A_X_comm.X ≅ HomotopyCategory.mk A_X :=
      (discreteInverseImageFunctor φ).mapIso U_A_iso
    letI := grpObjOfDiscreteIso φ.sourceTopos A_X A_X_comm.toGrp U_AX_iso
    IsMonHom (eqToHom (show (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) =
      HomotopyCategory.mk A_X.val from
        congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val φ A).symm)) := by
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
    preservesFiniteProducts_inverseImage φ
  let : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (discreteInverseImageFunctor φ) :=
    preservesFiniteProducts_discreteInverseImageFunctor φ
  let : (discreteInverseImageFunctor φ).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (discreteObjectsInclusion Y) :=
    CohomologyProductFunctoriality.preservesFiniteProducts_discreteObjectsInclusion φ.targetTopos
  let : (discreteObjectsInclusion Y).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    CohomologyProductFunctoriality.preservesFiniteProducts_discreteObjectsInclusion φ.sourceTopos
  let : (discreteObjectsInclusion X).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let A_X : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌ :=
    (discreteInverseImageMap φ).app (op ⦋0⦌) A
  let A_X_comm : CommGrp (discreteObjectsCategory X) := commGrpInverseImage φ A_comm
  let U_AX_iso : A_X_comm.X ≅ HomotopyCategory.mk A_X :=
    (discreteInverseImageFunctor φ).mapIso U_A_iso
  let θ : discreteObjectsInclusion Y ⋙ SSet.mapHomotopyCategory φ.inverseImage ≅
      discreteInverseImageFunctor φ ⋙ discreteObjectsInclusion X :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
      eqToIso (congrArg SSet.mapHomotopyCategory (discreteInverseImageMap_comp_ι φ).symm) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  have hθ_mon : letI := (discreteObjectsInclusion Y ⋙ SSet.mapHomotopyCategory φ.inverseImage).monObjObj A_comm.X
      letI := (discreteInverseImageFunctor φ ⋙ discreteObjectsInclusion X).monObjObj A_comm.X
      IsMonHom (θ.hom.app A_comm.X) :=
    isMonHom_natTrans_app_of_monoidal θ.hom A_comm.X
  have hθ_nat := θ.hom.naturality U_A_iso.hom
  let := grpObjOfDiscreteIso φ.targetTopos A A_comm.toGrp U_A_iso
  let := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
  let := grpObjOfDiscreteIso φ.sourceTopos A_X A_X_comm.toGrp U_AX_iso
  have hfac : eqToHom (show (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) =
        HomotopyCategory.mk A_X.val from
          congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val φ A).symm) =
      (SSet.mapHomotopyCategory φ.inverseImage).map ((discreteObjectsInclusion Y).map U_A_iso.inv) ≫
        θ.hom.app A_comm.X ≫ (discreteObjectsInclusion X).map U_AX_iso.hom := by
    have hnat : (SSet.mapHomotopyCategory φ.inverseImage).map ((discreteObjectsInclusion Y).map U_A_iso.hom) ≫
        θ.hom.app (HomotopyCategory.mk A) =
        θ.hom.app A_comm.X ≫ (discreteObjectsInclusion X).map U_AX_iso.hom := hθ_nat
    have hcancel : (SSet.mapHomotopyCategory φ.inverseImage).map ((discreteObjectsInclusion Y).map U_A_iso.inv) ≫
        (SSet.mapHomotopyCategory φ.inverseImage).map ((discreteObjectsInclusion Y).map U_A_iso.hom) =
        𝟙 ((SSet.mapHomotopyCategory φ.inverseImage).obj ((discreteObjectsInclusion Y).obj (HomotopyCategory.mk A))) := by
      rw [← (SSet.mapHomotopyCategory φ.inverseImage).map_comp,
        ← (discreteObjectsInclusion Y).map_comp, Iso.inv_hom_id,
        (discreteObjectsInclusion Y).map_id, (SSet.mapHomotopyCategory φ.inverseImage).map_id]
    have hθ_A : eqToHom (show (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) =
          HomotopyCategory.mk A_X.val from
            congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val φ A).symm) =
        θ.hom.app (HomotopyCategory.mk A) := by
      have key : ∀ (g : (truncatedObjects 0 Y : SSet.{u + 1}) ⟶ X)
          (hg : (truncatedObjects 0 Y).ι ≫ φ.inverseImage = g)
          (v : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌),
          (eqToIso (congrArg SSet.mapHomotopyCategory hg)).hom.app (HomotopyCategory.mk v) =
            eqToHom (by subst hg; rfl) := by
        rintro _ rfl v; rfl
      have hk := key _ (discreteInverseImageMap_comp_ι φ).symm A
      dsimp only [θ, IntervalCorrespondence.mapHomotopyCategoryCompIso]
      change eqToHom _ = 𝟙 _ ≫ (eqToIso (congrArg SSet.mapHomotopyCategory
        (discreteInverseImageMap_comp_ι φ).symm)).hom.app (HomotopyCategory.mk A) ≫ 𝟙 _
      rw [hk, Category.id_comp, Category.comp_id]
    exact hθ_A.trans ((Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) hcancel.symm).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hnat))))
  let F' := SSet.mapHomotopyCategory φ.inverseImage
  let D' := discreteInverseImageFunctor φ
  let IY := discreteObjectsInclusion Y
  let IX := discreteObjectsInclusion X
  let mA : MonObj (IY.obj (HomotopyCategory.mk A)) :=
    (grpObjOfDiscreteIso φ.targetTopos A A_comm.toGrp U_A_iso).toMonObj
  let mIY : MonObj (IY.obj A_comm.X) := IY.monObjObj A_comm.X
  let mFA : MonObj (F'.obj (IY.obj (HomotopyCategory.mk A))) :=
    (@Functor.monObjObj _ _ _ _ _ _ F' _ (IY.obj (HomotopyCategory.mk A)) mA)
  let mFIY : MonObj (F'.obj (IY.obj A_comm.X)) :=
    (@Functor.monObjObj _ _ _ _ _ _ F' _ (IY.obj A_comm.X) mIY)
  let mCompL : MonObj ((IY ⋙ F').obj A_comm.X) := (IY ⋙ F').monObjObj A_comm.X
  let mCompR : MonObj ((D' ⋙ IX).obj A_comm.X) := (D' ⋙ IX).monObjObj A_comm.X
  let mIXD : MonObj (IX.obj (D'.obj A_comm.X)) :=
    (@Functor.monObjObj _ _ _ _ _ _ IX _ (D'.obj A_comm.X) (D'.monObjObj A_comm.X))
  let mAX : MonObj (HomotopyCategory.mk A_X.val) :=
    (grpObjOfDiscreteIso φ.sourceTopos A_X A_X_comm.toGrp U_AX_iso).toMonObj
  have h0inv : @IsMonHom _ _ _ (IY.obj (HomotopyCategory.mk A)) (IY.obj A_comm.X) mA mIY
      (IY.map U_A_iso.inv) := by
    let : GrpObj (IY.obj (HomotopyCategory.mk A)) :=
      grpObjOfDiscreteIso φ.targetTopos A A_comm.toGrp U_A_iso
    let : GrpObj (IY.obj A_comm.X) := IY.grpObjObj
    have : IsMonHom (IY.mapIso U_A_iso).hom := isMonHom_grpObjOfIso (IY.mapIso U_A_iso)
    exact inferInstanceAs (IsMonHom (IY.mapIso U_A_iso).inv)
  have h1 : @IsMonHom _ _ _ (F'.obj (IY.obj (HomotopyCategory.mk A))) (F'.obj (IY.obj A_comm.X))
      mFA mFIY (F'.map (IY.map U_A_iso.inv)) := by
    let : MonObj (IY.obj (HomotopyCategory.mk A)) := mA
    let : MonObj (IY.obj A_comm.X) := mIY
    have : IsMonHom (IY.map U_A_iso.inv) := h0inv
    exact inferInstance
  have h12 := @instIsMonHomComp _ _ _ _ _ _ mFA mFIY mCompL _ _ h1
    (isMonHom_id_to_comp_monObjObj IY F' A_comm.X)
  have h123 := @instIsMonHomComp _ _ _ _ _ _ mFA mCompL mCompR _ _ h12 hθ_mon
  have h1234 := @instIsMonHomComp _ _ _ _ _ _ mFA mCompR mIXD _ _ h123
    (isMonHom_id_from_comp_monObjObj D' IX A_comm.X)
  have h5 : @IsMonHom _ _ _ (IX.obj (D'.obj A_comm.X)) (HomotopyCategory.mk A_X.val)
      mIXD mAX (IX.map U_AX_iso.hom) := by
    let : GrpObj (IX.obj A_X_comm.X) :=
      @Functor.grpObjObj _ _ _ _ _ _ IX _ (D'.obj A_comm.X) (D'.grpObjObj (G := A_comm.X))
    exact isMonHom_grpObjOfIso (IX.mapIso U_AX_iso)
  have hcomp := @instIsMonHomComp _ _ _ _ _ _ mFA mIXD mAX _ _ h1234 h5
  have hEq :
      ((((F'.map (IY.map U_A_iso.inv) ≫ 𝟙 _) ≫ θ.hom.app A_comm.X) ≫ 𝟙 _) ≫ IX.map U_AX_iso.hom) =
      eqToHom (show F'.obj (HomotopyCategory.mk A.val) = HomotopyCategory.mk A_X.val from
        congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val φ A).symm) := by
    simp only [Category.comp_id, Category.assoc]
    exact hfac.symm
  change @IsMonHom _ _ _ (F'.obj (IY.obj (HomotopyCategory.mk A))) (HomotopyCategory.mk A_X.val)
    mFA mAX _
  rw [← hEq]
  exact hcomp

end GeometricMorphismPreservation

/-! ## Section 2: Constant-slice pullback isomorphism and transport of `GerbeBanding` & `iso_u` -/

section ConstantSliceAndBandingBaseChange

/-- Any binary product diagram `y × A` over a final object `t` with a fixed lift `vA` of `A` in
`X_{/t}` yields a pullback square in `X` with sides `π₁ : y × A → y`, `π₂ : y × A → A`,
`!_y : y → t`, and the prescribed right side `bA := (overVertexEdgeStruct t vA).ofEq hvA rfl`. -/
private theorem exists_productPullbackSquare_over_final {X : SSet.{u + 1}} [X.Quasicategory]
    {t y A : X _⦋0⦌} (ht : IsFinal X t)
    (vA₀ : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (hvA₀ : (simplicialOvercategoryProjection (SSet.const t)).app (op ⦋0⦌) vA₀ = A)
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy) :
    ∃ (σ : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X) (by_ : Edge y t),
      IsPullbackSquare σ ∧
        IsSquareWithSides σ πy₁ πy₂ by_ ((overVertexEdgeStruct t vA₀).ofEq hvA₀ rfl) := by
  let S := simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : S.Quasicategory := quasicategory_simplicialOvercategory _
  let πt : S ⟶ X := simplicialOvercategoryProjection (SSet.const t)
  have htriv : (monomorphisms SSet.{u + 1}).rlp πt := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  let inclA : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints :=
    coprod.inr ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints
  have hinclA_mono : monomorphisms SSet.{u + 1} inclA := by
    rw [monomorphisms.iff]
    have h1 : Mono (coprod.inr : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) :=
      mono_of_mono_fac (coprod.inr_desc (𝟙 _) (𝟙 _))
    have h2 : Mono (simplicialJoinInr (Δ[0] : SSet.{u + 1}) twoPoints) :=
      LeanFormalizations.Quasicategories.mono_inr _ _
    exact mono_comp _ _
  have sq : CommSq (SSet.const vA₀) inclA πt qy :=
    ⟨by
      rw [SSet.const_comp, hvA₀]
      dsimp only [inclA]
      rw [Category.assoc, hqy, coprod.inr_desc]⟩
  obtain ⟨l⟩ := (htriv _ hinclA_mono).sq_hasLift sq |>.exists_lift
  let qtilde : simplicialJoin (Δ[0] : SSet.{u + 1}) twoPoints ⟶ S := l.l
  have hqtilde : qtilde ≫ πt = qy := l.fac_right
  have hqtilde_A : inclA ≫ qtilde = SSet.const vA₀ := l.fac_left
  have hlimtilde : IsLimitDiagram qtilde :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences
      (categoricalEquivalence_of_rlp_monomorphisms htriv) qtilde).1 (hqtilde.symm ▸ hlimy)
  let vy : S _⦋0⦌ := SSet.yonedaEquiv ((coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) ≫
    simplicialJoinInr _ _ ≫ qtilde)
  have hqtilde_base : simplicialJoinInr _ _ ≫ qtilde = coprod.desc (SSet.const vy) (SSet.const vA₀) := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [coprod.inr_desc]; exact hqtilde_A
  have hleg (i : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) {w : S _⦋0⦌}
      (hi : i ≫ coprod.desc (SSet.const vy) (SSet.const vA₀) = SSet.const w) :
      ∃ ev : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qtilde)) w,
        SSet.yonedaEquiv.symm ev.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ i) ≫ qtilde := by
    have hδ₁ : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← sourcePoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
    have hδ₀ : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [← targetPoint_arrowShapeIso, Category.assoc, arrowShapeIso, Iso.hom_inv_id, Category.comp_id]
    refine ⟨Edge.mk (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ i) ≫ qtilde)) ?_ ?_,
        Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₁, ← Category.assoc,
        simplicialJoinInl_naturality, Category.id_comp]
    · rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hδ₀, ← Category.assoc,
        simplicialJoinInr_naturality, Category.assoc, hqtilde_base, hi, SSet.yonedaEquiv_const]
  obtain ⟨ev₁, hev₁⟩ := hleg coprod.inl (coprod.inl_desc _ _)
  obtain ⟨ev₂, hev₂⟩ := hleg coprod.inr (coprod.inr_desc _ _)
  obtain ⟨σ, hσ, hσSides⟩ := hlimtilde.exists_isPullbackSquare_pair hqtilde_base hev₁ hev₂
  have hvy_proj : πt.app (op ⦋0⦌) vy = y := by
    have h1 : (coprod.inl : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) ≫ simplicialJoinInr _ _ ≫ qy =
        SSet.const y := by rw [hqy, coprod.inl_desc]
    rw [← hqtilde, ← Category.assoc, ← Category.assoc] at h1
    have h2 := congrArg SSet.yonedaEquiv h1
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h2
    exact h2
  have hev₁_edge : (ev₁.map πt).edge = πy₁.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hev₁, hy₁, Category.assoc, Category.assoc,
      hqtilde]
  have hev₂_edge : (ev₂.map πt).edge = πy₂.edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hev₂, hy₂, Category.assoc, Category.assoc,
      hqtilde]
  refine ⟨σ, (overVertexEdgeStruct t vy).ofEq hvy_proj rfl, hσ, ?_⟩
  exact ⟨by rw [← hev₁_edge]; exact hσSides.left,
    by rw [← hev₂_edge]; exact hσSides.top,
    hσSides.bottom, hσSides.right⟩

/-- Variant of `IsPullbackSquare.exists_paste` that also records `homMk xb' = homMk xb ≫ homMk bb`. -/
private theorem exists_paste_with_top {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xb' : Edge x b'), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' ∧ homMk xb' = homMk xb ≫ homMk bb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (hF₂.symm ▸ hs₂))).1
        (by rw [hτ₂]; exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (hF₁.symm ▸ hs₁))
  let G : Edge v₀ w₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₂, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hG : SSet.yonedaEquiv.symm G.edge = stdSimplex.δ 1 ≫ τ := Equiv.symm_apply_apply _ _
  have hs : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm G.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hG]
    exact hE
  have hb : ac'.edge = (G.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hG, Category.assoc, hτ, ← t.d₁, stdSimplex.δ_comp_yonedaEquiv_symm]
  have hx₀ : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]; exact (arrowVertexEdge v₀).src_eq.symm
  have hx₁ : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b' := by
    rw [← bc'.src_eq, h₂₃]; exact (arrowVertexEdge w₁).src_eq.symm
  let xb' : Edge x b' := (G.map (arrowEndpoint C 0)).ofEq hx₀ hx₁
  have htop : homMk xb' = homMk xb ≫ homMk bb := by
    have hcomp : homMk F₁ ≫ homMk F₂ = homMk G := by
      have hcs : Edge.CompStruct F₁ F₂ G :=
        ⟨SSet.yonedaEquiv τ,
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 2) (SSet.yonedaEquiv τ) = F₁.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₂, Equiv.apply_symm_apply],
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) (SSet.yonedaEquiv τ) = F₂.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp, hτ₀, Equiv.apply_symm_apply],
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 1) (SSet.yonedaEquiv τ) = G.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl⟩
      exact SSet.HomotopyCategory.homMk_comp_homMk hcs
    have h0 := congrArg (SSet.mapHomotopyCategory (arrowEndpoint C 0)).map hcomp
    rw [Functor.map_comp] at h0
    have hEdgeEq {p p' q q' : C _⦋0⦌} (hp : p = p') (hq : q = q')
        {e₁ : Edge p q} {e₂ : Edge p' q'} (he : e₁.edge = e₂.edge) :
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      subst hp hq; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    have hxb1 : (F₁.map (arrowEndpoint C 0)).edge = xb.edge := h₁₁.symm
    have hbb1 : (F₂.map (arrowEndpoint C 0)).edge = bb.edge := h₂₁.symm
    have hxb'1 : (G.map (arrowEndpoint C 0)).edge = xb'.edge := rfl
    have hmid : (arrowEndpoint C 0).app (op ⦋0⦌) v₁ = b := by
      rw [← bc.src_eq, h₁₃]; exact (arrowVertexEdge v₁).src_eq.symm
    have he1 := hEdgeEq hx₀ hmid hxb1
    have he2 := hEdgeEq hmid hx₁ hbb1
    have heG := hEdgeEq hx₀ hx₁ hxb'1
    change homMk (F₁.map (arrowEndpoint C 0)) ≫ homMk (F₂.map (arrowEndpoint C 0)) =
      homMk (G.map (arrowEndpoint C 0)) at h0
    rw [he1, he2, heG] at h0
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h0
    have hcancel := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hx₀.symm) ≫ k ≫
      eqToHom (congrArg HomotopyCategory.mk hx₁)) h0
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at hcancel
    exact hcancel.symm
  exact ⟨uncurry (SSet.yonedaEquiv.symm G.edge), xb', hs,
    (isSquareWithSides_uncurry_edge G).of_edge_eq h₁₀ rfl hb h₂₃, htop⟩

/-- Two pullback squares over the same cospan `a --ac--> c <--bc-- b` admit an isomorphism
`e : x₁ ≅ x₂` in `hC` commuting with both projections (`e.hom ≫ xa₂ = xa₁`, `e.hom ≫ xb₂ = xb₁`). -/
private theorem exists_iso_of_pullbackSquares_same_cospan {C : SSet.{u}} [C.Quasicategory]
    {x₁ x₂ a b c : C _⦋0⦌}
    {xa₁ : Edge x₁ a} {xb₁ : Edge x₁ b} {xa₂ : Edge x₂ a} {xb₂ : Edge x₂ b}
    {ac : Edge a c} {bc : Edge b c}
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C}
    (hs₁ : IsPullbackSquare s₁) (hs₂ : IsPullbackSquare s₂)
    (h₁ : IsSquareWithSides s₁ xa₁ xb₁ ac bc) (h₂ : IsSquareWithSides s₂ xa₂ xb₂ ac bc) :
    ∃ e : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂,
      e.hom ≫ homMk xa₂ = homMk xa₁ ∧ e.hom ≫ homMk xb₂ = homMk xb₁ := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₁, w₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨v₂, w₂, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : w₁ = w₂ := arrowVertex_ext (h₁₃.symm.trans h₂₃)
  have hCart₁ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₁.edge) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (hF₁.symm ▸ hs₁)
  have hCart₂ : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm F₂.edge) :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2 (hF₂.symm ▸ hs₂)
  have hid_comp : homMk (Edge.id a) ≫ homMk ac = homMk ac := by
    rw [SSet.HomotopyCategory.homMk_id, Category.id_comp]
  obtain ⟨t_base⟩ :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hid_comp
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  -- Lift the `Λ²₂` horn `(F₁, F₂)` over `t_base` using Cartesianness of `F₂`!
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  obtain ⟨σ, hσ₀, hσ₁, hσp⟩ := hCart₂.exists_triangle (SSet.yonedaEquiv.symm F₁.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_zero_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t_base.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t_base.d₀, h₂₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t_base.d₁, h₁₂, hedge])
  -- The `d₂` face of `σ` is a Cartesian edge over `Edge.id a`, hence an isomorphism in `Fun(Δ¹, C)`!
  have hCartE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 2 ≫ σ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) σ
      (by rw [hσ₀]; exact hCart₂)).2 (by rw [hσ₁]; exact hCart₁)
  let E : Edge v₁ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ σ))
    (by
      have h12 : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 1 := by
        simpa using (CosimplicialObject.δ_comp_δ stdSimplex (i := (1 : Fin 2)) (j := 1) le_rfl)
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h12,
        Category.assoc, hσ₁, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h02 : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 1 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 1) (by decide)
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h02,
        Category.assoc, hσ₀, F₂.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hE_edge : SSet.yonedaEquiv.symm E.edge = stdSimplex.δ 2 ≫ σ := Equiv.symm_apply_apply _ _
  have hE_base : (E.map (arrowEndpoint C 1)).edge = (Edge.id a).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hE_edge, Category.assoc, hσp, ← t_base.d₂, stdSimplex.δ_comp_yonedaEquiv_symm]
  -- `uncurry E` is a pullback square with bottom `Edge.id a` (an iso), so its top edge is an iso in `hC`!
  have hPbE : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm E.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hE_edge]
    exact hCartE
  have hx₁ : (arrowEndpoint C 0).app (op ⦋0⦌) v₁ = x₁ := by
    rw [← xa₁.src_eq, h₁₀]; exact (arrowVertexEdge v₁).src_eq.symm
  have hx₂ : (arrowEndpoint C 0).app (op ⦋0⦌) v₂ = x₂ := by
    rw [← xa₂.src_eq, h₂₀]; exact (arrowVertexEdge v₂).src_eq.symm
  let e_top : Edge x₁ x₂ := (E.map (arrowEndpoint C 0)).ofEq hx₁ hx₂
  have hsqE : IsSquareWithSides (uncurry (SSet.yonedaEquiv.symm E.edge))
      xa₁ e_top (Edge.id a) xa₂ :=
    (isSquareWithSides_uncurry_edge E).of_edge_eq h₁₀ rfl hE_base.symm h₂₀
  have hIsoTop : IsIso (homMk e_top) := by
    have hPbSwap : IsPullbackSquare ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        uncurry (SSet.yonedaEquiv.symm E.edge)) :=
      (isPullbackSquare_swap _).1 hPbE
    have hsqSwap : IsSquareWithSides ((β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫
        uncurry (SSet.yonedaEquiv.symm E.edge)) e_top xa₁ xa₂ (Edge.id a) :=
      hsqE.swap
    have hIdTrunc : IsTruncatedMorphism (-2) (Edge.id a) :=
      (isTruncatedMorphism_neg_two_iff_isIso _).2 (by
        rw [SSet.HomotopyCategory.homMk_id]; infer_instance)
    exact (isTruncatedMorphism_neg_two_iff_isIso e_top).1
      (isTruncatedMorphism_left_of_isPullbackSquare hPbSwap hsqSwap hIdTrunc)
  let e_iso : HomotopyCategory.mk x₁ ≅ HomotopyCategory.mk x₂ := asIso (homMk e_top)
  refine ⟨e_iso, ?_, ?_⟩
  · have hcomm := hsqE.homMk_comp_eq
    rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at hcomm
    exact hcomm.symm
  · have hcomp : homMk E ≫ homMk F₂ = homMk F₁ := by
      have hcs : Edge.CompStruct E F₂ F₁ :=
        ⟨SSet.yonedaEquiv σ,
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 2) (SSet.yonedaEquiv σ) = E.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl,
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 0) (SSet.yonedaEquiv σ) = F₂.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₀, Equiv.apply_symm_apply],
          by change (((ihom (Δ[1] : SSet.{u})).obj C).δ 1) (SSet.yonedaEquiv σ) = F₁.edge
             rw [← stdSimplex.yonedaEquiv_δ_comp, hσ₁, Equiv.apply_symm_apply]⟩
      exact SSet.HomotopyCategory.homMk_comp_homMk hcs
    have h0 := congrArg (SSet.mapHomotopyCategory (arrowEndpoint C 0)).map hcomp
    rw [Functor.map_comp] at h0
    change homMk (E.map (arrowEndpoint C 0)) ≫ homMk (F₂.map (arrowEndpoint C 0)) =
      homMk (F₁.map (arrowEndpoint C 0)) at h0
    have hwb : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b := by
      rw [← bc.src_eq, h₁₃]; exact (arrowVertexEdge w₁).src_eq.symm
    have hEdgeEq {p p' q q' : C _⦋0⦌} (hp : p = p') (hq : q = q')
        {e₁ : Edge p q} {e₂ : Edge p' q'} (he : e₁.edge = e₂.edge) :
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk hp) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hq.symm) := by
      subst hp hq; rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    rw [hEdgeEq hx₁ hx₂ (e₂ := e_top) rfl,
      hEdgeEq hx₂ hwb h₂₁.symm, hEdgeEq hx₁ hwb h₁₁.symm] at h0
    have hcancel := congrArg (fun k ↦ eqToHom (congrArg HomotopyCategory.mk hx₁.symm) ≫ k ≫
      eqToHom (congrArg HomotopyCategory.mk hwb)) h0
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] at hcancel
    exact hcancel

/-- The canonical comparison map `pullbackConstantSliceMap P : P.functor (y × A) ⟶ z × A` in
`h(X_{/z})` is an isomorphism in any `∞`-topos `X`. -/
theorem isIso_pullbackConstantSliceMap {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {z y A : X _⦋0⦌}
    {e : Edge z y} (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A))
    (hlimz : IsLimitDiagram qz)
    {πz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) z}
    {πz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) A}
    (hz₁ : SSet.yonedaEquiv.symm πz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm πz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz) :
    IsIso (pullbackConstantSliceMap P πy₁ πy₂ hqz hlimz hz₁ hz₂) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨htTerm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory
  -- Pick ONE fixed lift `vA₀` of `A` in `X_{/t}` so `σy` and `σz` share the exact same right edge `bA`!
  let πt := simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have htriv : (monomorphisms SSet.{u + 1}).rlp πt := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  obtain ⟨lA⟩ := (htriv _ (show monomorphisms SSet.{u + 1} ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι) by
    rw [monomorphisms.iff]; infer_instance)).sq_hasLift
    (f := (SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).to _)
    (g := SSet.const A)
    ⟨(SSet.Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u + 1}))).hom_ext _ _⟩ |>.exists_lift
  let vA₀ := SSet.yonedaEquiv lA.l
  have hvA₀ : πt.app (op ⦋0⦌) vA₀ = A := by
    dsimp only [vA₀]; rw [← SSet.yonedaEquiv_comp, lA.fac_right, SSet.yonedaEquiv_const]
  obtain ⟨σy, by_, hσy, hσySides⟩ :=
    exists_productPullbackSquare_over_final ht vA₀ hvA₀ hqy hlimy hy₁ hy₂
  obtain ⟨σz, bz_, hσz, hσzSides⟩ :=
    exists_productPullbackSquare_over_final ht vA₀ hvA₀ hqz hlimz hz₁ hz₂
  let v := overcategoryVertex πy₁
  have hv_proj : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy) :=
    simplicialOvercategoryProjection_overcategoryVertex πy₁
  have hP_sides : IsSquareWithSides (P.objectSquare v)
      (overVertexEdgeStruct z (P.functor.app (op ⦋0⦌) v))
      ((P.edge v).ofEq rfl hv_proj) e πy₁ :=
    ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor v,
     (P.objectSquare_zero v).symm,
     (P.objectSquare_one v).symm,
     by rw [← P.yonedaEquiv_symm_overVertexEdgeStruct v, overVertexEdgeStruct_overcategoryVertex]⟩
  obtain ⟨σ_outer, g_top, hσ_outer, hσ_outerSides, hg_top⟩ :=
    exists_paste_with_top (P.isPullbackSquare_objectSquare v) hσy hP_sides hσySides
      (htTerm.hom_ext _ _)
  obtain ⟨iso_X, hiso_z, hiso_A⟩ :=
    exists_iso_of_pullbackSquares_same_cospan hσ_outer hσz hσ_outerSides hσzSides
  -- Compare `iso_X.hom` with `π_z!(pullbackConstantSliceMap)` in `hX` using the binary product `qz`!
  let f := pullbackConstantSliceMap P πy₁ πy₂ hqz hlimz hz₁ hz₂
  have hf_X_eq : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map f ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πz₁)) = iso_X.hom := by
    obtain ⟨i_slice, hi_slice⟩ := exists_sliceSourceHom_eq iso_X.hom hiso_z
    let f_cast : HomotopyCategory.mk (overcategoryVertex (overVertexEdgeStruct z (P.functor.app (op ⦋0⦌) v))) ⟶
        HomotopyCategory.mk (overcategoryVertex πz₁) :=
      eqToHom (congrArg HomotopyCategory.mk (overcategoryVertex_overVertexEdgeStruct z (P.functor.app (op ⦋0⦌) v))) ≫ f
    have hsrc : sliceSourceHom f_cast =
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map f ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex πz₁)) := by
      dsimp only [sliceSourceHom, f_cast]
      rw [Functor.map_comp, eqToHom_map]
      have h1 : ∀ {a b c d : X _⦋0⦌} (hab : a = b) (hcd : c = d)
          (m : HomotopyCategory.mk b ⟶ HomotopyCategory.mk c),
          eqToHom (congrArg HomotopyCategory.mk hab.symm) ≫
            (eqToHom (congrArg HomotopyCategory.mk hab) ≫ m) ≫
            eqToHom (congrArg HomotopyCategory.mk hcd) =
          m ≫ eqToHom (congrArg HomotopyCategory.mk hcd) := by
        rintro _ _ _ _ rfl rfl m; simp
      exact h1 (congrArg ((simplicialOvercategoryProjection (SSet.const z)).app (op ⦋0⦌))
        (overcategoryVertex_overVertexEdgeStruct z (P.functor.app (op ⦋0⦌) v)))
        (simplicialOvercategoryProjection_overcategoryVertex πz₁)
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map f)
    have hEqSlice : f_cast = i_slice := by
      refine hlimz.eq_of_sliceSourceHom_comp_eq hqz hz₁ hz₂ ?_
      rw [hi_slice, hiso_A, hg_top, hsrc]
      refine (Category.assoc _ _ _).trans ?_
      dsimp only [f]
      refine (sliceSourceHom_pullbackConstantSliceMap_comp P πy₁ πy₂ hqz hlimz hz₁ hz₂).trans ?_
      have hEdgeCast : homMk ((P.edge v).ofEq rfl hv_proj) =
          homMk (P.edge v) ≫ eqToHom (congrArg HomotopyCategory.mk hv_proj) := by
        have key : ∀ {p q q' : X _⦋0⦌} (hq : q = q') (e : Edge p q),
            homMk (e.ofEq rfl hq) = homMk e ≫ eqToHom (congrArg HomotopyCategory.mk hq) := by
          rintro _ _ _ rfl e; simp; rfl
        exact key hv_proj (P.edge v)
      rw [hEdgeCast, Category.assoc]
    rw [← hsrc, hEqSlice, hi_slice]
  have hIso_π : IsIso ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map f) := by
    let eProj : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).obj
          (HomotopyCategory.mk (overcategoryVertex πz₁)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) :=
      eqToIso (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πz₁))
    have h1 : IsIso ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z))).map f ≫
        eProj.hom) := hf_X_eq.symm ▸ Iso.isIso_hom iso_X
    exact IsIso.of_isIso_comp_right _ eProj.hom
  obtain ⟨σf, hσf⟩ := exists_edge_of_homotopyCategory_hom f
  rw [← hσf] at hIso_π
  change IsIso f
  rw [← hσf]
  have hTrunc_π : IsTruncatedMorphism (-2)
      (σf.map (simplicialOvercategoryProjection (SSet.const z))) :=
    (isTruncatedMorphism_neg_two_iff_isIso _).2 hIso_π
  exact (isTruncatedMorphism_neg_two_iff_isIso σf).1
    (((isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff (-2) σf).2
      hTrunc_π)

/-- The canonical isomorphism `pullbackConstantSliceIso : P.functor (y × A) ≅ z × A` in
`h(X_{/z})`. -/
def pullbackConstantSliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {z y A : X _⦋0⦌}
    {e : Edge z y} (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A))
    (hlimz : IsLimitDiagram qz)
    {πz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) z}
    {πz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) A}
    (hz₁ : SSet.yonedaEquiv.symm πz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm πz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz) :
    HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex πy₁)) ≅
      HomotopyCategory.mk (overcategoryVertex πz₁) :=
  haveI := isIso_pullbackConstantSliceMap hX P hqy hlimy hy₁ hy₂ hqz hlimz hz₁ hz₂
  asIso (pullbackConstantSliceMap P πy₁ πy₂ hqz hlimz hz₁ hz₂)

/-- `mapHomotopyCategory P.functor` preserves finite products for any slice pullback `P` in an
`∞`-topos `X`. -/
theorem preservesFiniteProducts_slicePullback_functor {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {z y : X _⦋0⦌} {e : Edge z y}
    (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge)) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  refine preservesFiniteProducts_mapHomotopyCategory P.functor fun A _ d ↦ ?_
  have : (nerve (Discrete A)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct A).symm
  obtain ⟨q, hq, hlim⟩ :=
    hX.connectivityAmbient.exists_isLimitDiagram_overcategory y (nerve (Discrete A)) d
  exact ⟨q, hq, hlim, P.isLimitDiagram_comp_functor hlim⟩

/-- `pullbackConstantSliceIso P : P.functor (y × A) ≅ z × A` is a homomorphism of group objects
in `h(X_{/z})`. -/
theorem isMonHom_pullbackConstantSliceIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {z y A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {e : Edge z y} (P : SlicePullback (SSet.const z) (SSet.const y) (SSet.yonedaEquiv.symm e.edge))
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqz : simplicialJoinInr _ _ ≫ qz = coprod.desc (SSet.const z) (SSet.const A))
    (hlimz : IsLimitDiagram qz)
    {πz₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) z}
    {πz₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) A}
    (hz₁ : SSet.yonedaEquiv.symm πz₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qz)
    (hz₂ : SSet.yonedaEquiv.symm πz₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qz) :
    letI : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
      preservesFiniteProducts_slicePullback_functor hX P
    letI : (SSet.mapHomotopyCategory P.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI : GrpObj (HomotopyCategory.mk (P.functor.app (op ⦋0⦌) (overcategoryVertex πy₁))) :=
      (SSet.mapHomotopyCategory P.functor).grpObjObj
        (G := HomotopyCategory.mk (overcategoryVertex πy₁))
    letI := constantSliceGrpObj hqz hlimz hz₁ hz₂
    IsMonHom (pullbackConstantSliceIso hX P hqy hlimy hy₁ hy₂ hqz hlimz hz₁ hz₂).hom := by
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory P.functor) :=
    preservesFiniteProducts_slicePullback_functor hX P
  let : (SSet.mapHomotopyCategory P.functor).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let := (SSet.mapHomotopyCategory P.functor).grpObjObj
    (G := HomotopyCategory.mk (overcategoryVertex πy₁))
  let := constantSliceGrpObj hqz hlimz hz₁ hz₂
  let M_y := HomotopyCategory.mk (overcategoryVertex πy₁)
  let F := SSet.mapHomotopyCategory P.functor
  let φ_map : F.obj M_y ⟶ HomotopyCategory.mk (overcategoryVertex πz₁) :=
    pullbackConstantSliceMap P πy₁ πy₂ hqz hlimz hz₁ hz₂
  change IsMonHom φ_map
  refine isMonHom_of_comp_mul φ_map fun {W} a b ↦ ?_
  apply (constantSliceRepresentableEquiv hqz hlimz hz₁ hz₂ W).injective
  rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply,
    constantSliceGrpObj_mul_comp hqz hlimz hz₁ hz₂]
  -- Evaluate LHS `(a * b) ≫ φ_map` under `π_z! ≫ πz₂`.
  let πz := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let πy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
  -- Naturality of `P.edge` for any morphism in `h(X_{/y})`:
  let eP (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      πz.obj (F.obj (HomotopyCategory.mk v)) ⟶ πy.obj (HomotopyCategory.mk v) :=
    homMk (P.edge v)
  have hPnat : ∀ {u v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (f : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v),
      πz.map (F.map f) ≫ eP v = eP u ≫ πy.map f := by
    intro u v f
    obtain ⟨σ, rfl⟩ := exists_edge_of_homotopyCategory_hom f
    exact (P.homMk_edge_naturality σ).symm
  -- Express `M_y ⊗ M_y` as `HomotopyCategory.mk p_y`:
  let p_y : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌ :=
    HomotopyCategory.objEquiv (M_y ⊗ M_y)
  have hp_y : HomotopyCategory.mk p_y = M_y ⊗ M_y := HomotopyCategory.objEquiv.symm_apply_apply _
  let μ_y : HomotopyCategory.mk p_y ⟶ M_y := eqToHom hp_y ≫ μ[M_y]
  let fst_y : HomotopyCategory.mk p_y ⟶ M_y := eqToHom hp_y ≫ fst M_y M_y
  let snd_y : HomotopyCategory.mk p_y ⟶ M_y := eqToHom hp_y ≫ snd M_y M_y
  have hy_proj : πy.obj M_y = HomotopyCategory.mk
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πy₁)
  have hz_proj : πz.obj (HomotopyCategory.mk (overcategoryVertex πz₁)) = HomotopyCategory.mk
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qz)) :=
    congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πz₁)
  have hmul_y : πy.map μ_y ≫ eqToHom hy_proj ≫ homMk πy₂ =
      (πy.map fst_y ≫ eqToHom hy_proj ≫ homMk πy₂) *
      (πy.map snd_y ≫ eqToHom hy_proj ≫ homMk πy₂) := by
    have h := constantSliceGrpObj_mul_comp hqy hlimy hy₁ hy₂ fst_y snd_y
    have hmul_eq : fst_y * snd_y = μ_y := by
      rw [Hom.mul_def]; dsimp only [fst_y, snd_y, μ_y]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    rwa [hmul_eq] at h
  have hφ_comp : πz.map φ_map ≫ eqToHom hz_proj ≫ homMk πz₂ =
      eP (overcategoryVertex πy₁) ≫ eqToHom hy_proj ≫ homMk πy₂ :=
    sliceSourceHom_pullbackConstantSliceMap_comp P πy₁ πy₂ hqz hlimz hz₁ hz₂
  have hLHS : πz.map ((a * b) ≫ φ_map) ≫ eqToHom hz_proj ≫ homMk πz₂ =
      πz.map (lift a b ≫ Functor.LaxMonoidal.μ F M_y M_y ≫ F.map (eqToHom hp_y.symm)) ≫
        eP p_y ≫ πy.map μ_y ≫ eqToHom hy_proj ≫ homMk πy₂ := by
    rw [Hom.mul_def]
    change πz.map ((lift a b ≫ Functor.LaxMonoidal.μ F M_y M_y ≫ F.map μ[M_y]) ≫ φ_map) ≫
      eqToHom hz_proj ≫ homMk πz₂ = _
    rw [πz.map_comp, Category.assoc, hφ_comp]
    have hμ : lift a b ≫ Functor.LaxMonoidal.μ F M_y M_y ≫ F.map μ[M_y] =
        (lift a b ≫ Functor.LaxMonoidal.μ F M_y M_y ≫ F.map (eqToHom hp_y.symm)) ≫ F.map μ_y := by
      dsimp only [μ_y]
      rw [Category.assoc, Category.assoc, ← F.map_comp, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [hμ, πz.map_comp, Category.assoc, ← Category.assoc (πz.map (F.map μ_y)),
      hPnat μ_y, Category.assoc]
  have hdist {A' B' C' : X.HomotopyCategory} [MonObj C'] (k : A' ⟶ B') (x y : B' ⟶ C') :
      k ≫ (x * y) = (k ≫ x) * (k ≫ y) := by
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
  change πz.map ((a * b) ≫ φ_map) ≫ eqToHom hz_proj ≫ homMk πz₂ =
    (πz.map (a ≫ φ_map) ≫ eqToHom hz_proj ≫ homMk πz₂) *
    (πz.map (b ≫ φ_map) ≫ eqToHom hz_proj ≫ homMk πz₂)
  rw [hLHS, hmul_y, hdist, hdist]
  congr 1
  · rw [← Category.assoc _ (eP p_y), ← Category.assoc _ (πy.map fst_y),
      Category.assoc _ (eP p_y), ← hPnat fst_y, ← Category.assoc (πz.map _), ← πz.map_comp,
      Category.assoc, Category.assoc, Category.assoc, ← F.map_comp]
    have h1 : eqToHom hp_y.symm ≫ fst_y = fst M_y M_y := by
      dsimp only [fst_y]; rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h1, Functor.Monoidal.μ_fst, lift_fst, πz.map_comp, Category.assoc, hφ_comp]
  · rw [← Category.assoc _ (eP p_y), ← Category.assoc _ (πy.map snd_y),
      Category.assoc _ (eP p_y), ← hPnat snd_y, ← Category.assoc (πz.map _), ← πz.map_comp,
      Category.assoc, Category.assoc, Category.assoc, ← F.map_comp]
    have h2 : eqToHom hp_y.symm ≫ snd_y = snd M_y M_y := by
      dsimp only [snd_y]; rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [h2, Functor.Monoidal.μ_snd, lift_snd, πz.map_comp, Category.assoc, hφ_comp]

/-- Transport `SphereHomotopyGroupData` along any geometric morphism `φ : X ⟶ Y` of `∞`-topoi. -/
def sphereHomotopyGroupData_inverseImage {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} X Y) {m : ℕ} {y : Y _⦋0⦌}
    (piY : SphereHomotopyGroupData φ.targetTopos m y)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] :
    SphereHomotopyGroupData φ.sourceTopos m (φ.inverseImage.app (op ⦋0⦌) y) := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let F := φ.inverseImage
  let Φ := pointSliceMap F y
  let hq' : simplicialJoinInr _ _ ≫ (piY.q ≫ F) = SSet.const (F.app (op ⦋0⦌) y) := by
    rw [← Category.assoc, piY.hq, SSet.const_comp]
  have hlim' : IsLimitDiagram (piY.q ≫ F) :=
    φ.leftExact.isLimitDiagram_postcomp (by infer_instance : (∂Δ[m + 1 + 1] : SSet.{u + 1}).Finite)
      piY.hlim
  let hEval : Φ.app (op ⦋0⦌) (cotensorEvaluation piY.q piY.hq (boundaryLastVertex (m + 1))) =
      cotensorEvaluation (piY.q ≫ F) hq' (boundaryLastVertex (m + 1)) :=
    pointSliceMap_cotensorEvaluation F piY.hq hq' (boundaryLastVertex (m + 1))
  let τ' : Edge (cotensorEvaluation (piY.q ≫ F) hq' (boundaryLastVertex (m + 1)))
      (Φ.app (op ⦋0⦌) piY.t) :=
    (piY.τ.map Φ).ofEq hEval rfl
  have hτ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ'.edge) := by
    have hc : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
        (piY.τ.map (simplicialOvercategoryProjection _)) :=
      φ.targetTopos.isNConnective_map_of_isLocalizationMorphism_zero piY.τ piY.hτ
    rw [connectivityDegreeOfInt_natCast] at hc
    have hc' := φ.targetTopos.connectivityAmbient.isNConnective_map_of_isLeftExact
      φ.sourceTopos.connectivityAmbient φ.leftExact
      (fun _ _ _ he ↦ φ.adjunction.isEffectiveEpimorphism_map φ.leftExact he) 1 hc
    have hedge : (τ'.map (simplicialOvercategoryProjection _)).edge =
        ((piY.τ.map (simplicialOvercategoryProjection _)).map F).edge :=
      ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection F y) (op ⦋1⦌)) piY.τ.edge
    have ht : IsTruncatedObject 0 (Φ.app (op ⦋0⦌) piY.t) := by
      have htY : IsTruncatedObject 0 piY.t := piY.isTruncatedObject
      rw [← overcategoryVertex_overVertexEdgeStruct y piY.t,
        ← isTruncatedMorphism_iff_isTruncatedObject_overcategory] at htY
      rw [← overcategoryVertex_overVertexEdgeStruct y piY.t, pointSliceMap_overcategoryVertex,
        ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
      exact φ.isTruncatedMorphism_inverseImage 0 _ htY
    refine φ.sourceTopos.connectivityAmbient.isLocalizationMorphism_overcategory τ' (n := 0) ?_ ht
    change IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ)) _
    rw [connectivityDegreeOfInt_natCast]
    exact (isNConnective_iff_of_edge_eq hedge _).2 hc'
  let := piY.cartSlice
  let := piY.grpObj
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Φ) :=
    preservesFiniteProducts_pointSliceMap_inverseImage φ y
  let : (SSet.mapHomotopyCategory Φ).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let G' : GrpObj (HomotopyCategory.mk (Φ.app (op ⦋0⦌) piY.t)) :=
    (SSet.mapHomotopyCategory Φ).grpObjObj (G := HomotopyCategory.mk piY.t)
  have hτ'_mon : letI := sphereEvaluationGrpObj hq' hlim'; letI := G'; IsMonHom (homMk τ') := by
    let := sphereEvaluationGrpObj piY.hq piY.hlim
    let := sphereEvaluationGrpObj hq' hlim'
    let := (SSet.mapHomotopyCategory Φ).grpObjObj (G := HomotopyCategory.mk piY.t)
    let E := cotensorEvaluation piY.q piY.hq (boundaryLastVertex (m + 1))
    let E' := cotensorEvaluation (piY.q ≫ F) hq' (boundaryLastVertex (m + 1))
    let := (SSet.mapHomotopyCategory Φ).grpObjObj (G := HomotopyCategory.mk E)
    have hEval_obj : (SSet.mapHomotopyCategory Φ).obj (HomotopyCategory.mk E) =
        HomotopyCategory.mk E' := congrArg HomotopyCategory.mk hEval
    have hε_mon : IsMonHom (eqToHom hEval_obj) := by
      refine isMonHom_of_comp_mul (eqToHom hEval_obj) fun {W} a b ↦ ?_
      have hMulE : (SSet.mapHomotopyCategory Φ).map μ[HomotopyCategory.mk E] ≫
            eqToHom hEval_obj =
          ((SSet.mapHomotopyCategory Φ).map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫
            eqToHom hEval_obj) *
          ((SSet.mapHomotopyCategory Φ).map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫
            eqToHom hEval_obj) := by
        have h := map_mul_cotensorEvaluation F piY.hq piY.hlim hq' hlim'
          (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E))
          (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E))
        have hfs : fst (HomotopyCategory.mk E) (HomotopyCategory.mk E) *
            snd (HomotopyCategory.mk E) (HomotopyCategory.mk E) = μ[HomotopyCategory.mk E] := by
          rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
        rwa [hfs] at h
      have hMulΦ : μ[(SSet.mapHomotopyCategory Φ).obj (HomotopyCategory.mk E)] ≫
            eqToHom hEval_obj =
          (eqToHom hEval_obj ⊗ₘ eqToHom hEval_obj) ≫ μ[HomotopyCategory.mk E'] := by
        change (Functor.LaxMonoidal.μ (SSet.mapHomotopyCategory Φ) (HomotopyCategory.mk E)
            (HomotopyCategory.mk E) ≫
            (SSet.mapHomotopyCategory Φ).map μ[HomotopyCategory.mk E]) ≫ _ = _
        refine Eq.trans (Category.assoc _ _ _) ?_
        rw [hMulE, Hom.mul_def]
        refine Eq.trans (Category.assoc _ _ _).symm ?_
        rw [comp_lift, ← Category.assoc, Functor.Monoidal.μ_fst, ← Category.assoc,
          Functor.Monoidal.μ_snd]
        congr 1
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, hMulΦ, lift_map_assoc]
    have hε_inv_mon : IsMonHom (eqToHom hEval_obj.symm) := by
      have : IsMonHom (eqToIso hEval_obj).hom := hε_mon
      exact inferInstanceAs (IsMonHom (eqToIso hEval_obj).inv)
    have hΦτ_mon : IsMonHom ((SSet.mapHomotopyCategory Φ).map (homMk piY.τ)) := by
      have := piY.isMonHom_τ
      exact inferInstance
    have hτ'_eq : (homMk τ' : HomotopyCategory.mk E' ⟶
        (SSet.mapHomotopyCategory Φ).obj (HomotopyCategory.mk piY.t)) =
        eqToHom hEval_obj.symm ≫ (SSet.mapHomotopyCategory Φ).map (homMk piY.τ) := by
      have key : ∀ {p p' q : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
            (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌} (hp : p = p') (e : Edge p q),
          homMk (e.ofEq hp rfl) = eqToHom (congrArg HomotopyCategory.mk hp.symm) ≫ homMk e := by
        rintro _ _ _ rfl e; simp; rfl
      exact key hEval (piY.τ.map Φ)
    have hcomp_mon : IsMonHom (eqToHom hEval_obj.symm ≫
        (SSet.mapHomotopyCategory Φ).map (homMk piY.τ)) := inferInstance
    exact hτ'_eq.symm ▸ hcomp_mon
  exact ⟨piY.q ≫ F, hq', hlim', Φ.app (op ⦋0⦌) piY.t, τ', hτ', cartSliceX, G', hτ'_mon⟩

/-- Private helper: any isomorphism `e : B₁ ≅ B₂` in `hX` induces a canonical isomorphism
`y × B₁ ≅ y × B₂` in `h(X_{/y})`, characterized by postcomposition with the second projection. -/
private def constantSliceIsoOfIso {X : SSet.{u + 1}} [X.Quasicategory] {y B₁ B₂ : X _⦋0⦌}
    (e : HomotopyCategory.mk B₁ ≅ HomotopyCategory.mk B₂)
    {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = coprod.desc (SSet.const y) (SSet.const B₁))
    (hlim₁ : IsLimitDiagram q₁)
    {π₁₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₁)) y}
    {π₁₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₁)) B₁}
    (h₁₁ : SSet.yonedaEquiv.symm π₁₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₁)
    (h₁₂ : SSet.yonedaEquiv.symm π₁₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₁)
    {q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = coprod.desc (SSet.const y) (SSet.const B₂))
    (hlim₂ : IsLimitDiagram q₂)
    {π₂₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₂)) y}
    {π₂₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₂)) B₂}
    (h₂₁ : SSet.yonedaEquiv.symm π₂₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₂)
    (h₂₂ : SSet.yonedaEquiv.symm π₂₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₂) :
    HomotopyCategory.mk (overcategoryVertex π₁₁) ≅ HomotopyCategory.mk (overcategoryVertex π₂₁) :=
  letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let πy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have h1 : πy.obj (HomotopyCategory.mk (overcategoryVertex π₁₁)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₁)) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex π₁₁))
  have h2 : πy.obj (HomotopyCategory.mk (overcategoryVertex π₂₁)) =
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₂)) :=
    (SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex π₂₁))
  let fwd := (constantSliceRepresentableEquiv hq₂ hlim₂ h₂₁ h₂₂
    (HomotopyCategory.mk (overcategoryVertex π₁₁))).symm (eqToHom h1 ≫ homMk π₁₂ ≫ e.hom)
  let inv := (constantSliceRepresentableEquiv hq₁ hlim₁ h₁₁ h₁₂
    (HomotopyCategory.mk (overcategoryVertex π₂₁))).symm (eqToHom h2 ≫ homMk π₂₂ ≫ e.inv)
  { hom := fwd
    inv := inv
    hom_inv_id := by
      have hfwd : πy.map fwd ≫ eqToHom h2 ≫ homMk π₂₂ = eqToHom h1 ≫ homMk π₁₂ ≫ e.hom := by
        have h := (constantSliceRepresentableEquiv hq₂ hlim₂ h₂₁ h₂₂
          (HomotopyCategory.mk (overcategoryVertex π₁₁))).apply_symm_apply
          (eqToHom h1 ≫ homMk π₁₂ ≫ e.hom)
        rw [constantSliceRepresentableEquiv_apply] at h
        exact h
      have hinv : πy.map inv ≫ eqToHom h1 ≫ homMk π₁₂ = eqToHom h2 ≫ homMk π₂₂ ≫ e.inv := by
        have h := (constantSliceRepresentableEquiv hq₁ hlim₁ h₁₁ h₁₂
          (HomotopyCategory.mk (overcategoryVertex π₂₁))).apply_symm_apply
          (eqToHom h2 ≫ homMk π₂₂ ≫ e.inv)
        rw [constantSliceRepresentableEquiv_apply] at h
        exact h
      apply (constantSliceRepresentableEquiv hq₁ hlim₁ h₁₁ h₁₂ _).injective
      rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
      change πy.map (fwd ≫ inv) ≫ eqToHom h1 ≫ homMk π₁₂ = πy.map (𝟙 _) ≫ eqToHom h1 ≫ homMk π₁₂
      rw [πy.map_comp, πy.map_id, Category.id_comp, Category.assoc, hinv,
        ← Category.assoc _ (homMk π₂₂), ← Category.assoc (πy.map fwd), hfwd,
        Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    inv_hom_id := by
      have hfwd : πy.map fwd ≫ eqToHom h2 ≫ homMk π₂₂ = eqToHom h1 ≫ homMk π₁₂ ≫ e.hom := by
        have h := (constantSliceRepresentableEquiv hq₂ hlim₂ h₂₁ h₂₂
          (HomotopyCategory.mk (overcategoryVertex π₁₁))).apply_symm_apply
          (eqToHom h1 ≫ homMk π₁₂ ≫ e.hom)
        rw [constantSliceRepresentableEquiv_apply] at h
        exact h
      have hinv : πy.map inv ≫ eqToHom h1 ≫ homMk π₁₂ = eqToHom h2 ≫ homMk π₂₂ ≫ e.inv := by
        have h := (constantSliceRepresentableEquiv hq₁ hlim₁ h₁₁ h₁₂
          (HomotopyCategory.mk (overcategoryVertex π₂₁))).apply_symm_apply
          (eqToHom h2 ≫ homMk π₂₂ ≫ e.inv)
        rw [constantSliceRepresentableEquiv_apply] at h
        exact h
      apply (constantSliceRepresentableEquiv hq₂ hlim₂ h₂₁ h₂₂ _).injective
      rw [constantSliceRepresentableEquiv_apply, constantSliceRepresentableEquiv_apply]
      change πy.map (inv ≫ fwd) ≫ eqToHom h2 ≫ homMk π₂₂ = πy.map (𝟙 _) ≫ eqToHom h2 ≫ homMk π₂₂
      rw [πy.map_comp, πy.map_id, Category.id_comp, Category.assoc, hfwd,
        ← Category.assoc _ (homMk π₁₂), ← Category.assoc (πy.map inv), hinv,
        Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id] }

private theorem constantSliceIsoOfIso_hom_proj {X : SSet.{u + 1}} [X.Quasicategory] {y B₁ B₂ : X _⦋0⦌}
    (e : HomotopyCategory.mk B₁ ≅ HomotopyCategory.mk B₂)
    {q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = coprod.desc (SSet.const y) (SSet.const B₁))
    (hlim₁ : IsLimitDiagram q₁)
    {π₁₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₁)) y}
    {π₁₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₁)) B₁}
    (h₁₁ : SSet.yonedaEquiv.symm π₁₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₁)
    (h₁₂ : SSet.yonedaEquiv.symm π₁₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₁)
    {q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = coprod.desc (SSet.const y) (SSet.const B₂))
    (hlim₂ : IsLimitDiagram q₂)
    {π₂₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₂)) y}
    {π₂₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q₂)) B₂}
    (h₂₁ : SSet.yonedaEquiv.symm π₂₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q₂)
    (h₂₂ : SSet.yonedaEquiv.symm π₂₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q₂) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (constantSliceIsoOfIso e hq₁ hlim₁ h₁₁ h₁₂ hq₂ hlim₂ h₂₁ h₂₂).hom ≫
      eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex π₂₁))) ≫ homMk π₂₂ =
    eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex π₁₁))) ≫ homMk π₁₂ ≫ e.hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have h := (constantSliceRepresentableEquiv hq₂ hlim₂ h₂₁ h₂₂
    (HomotopyCategory.mk (overcategoryVertex π₁₁))).apply_symm_apply
    (eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex π₁₁))) ≫ homMk π₁₂ ≫ e.hom)
  rw [constantSliceRepresentableEquiv_apply] at h
  exact h

/-- Private helper: the constant-slice comparison isomorphism
`pointSliceMap φ.inverseImage y (y × A) ≅ (φ.inverseImage y) × A'` in `h(X_{/φ^* y})` induced by a
group isomorphism `eA : φ.inverseImage A ≅ A'` in `hX`. -/
private def constantSliceInverseImageIso {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} X Y)
    {y : Y _⦋0⦌} {A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (A' : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    {qX : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqX : simplicialJoinInr _ _ ≫ qX =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimX : IsLimitDiagram qX)
    {πX₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πX₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX)) A'.val}
    (hX₁ : SSet.yonedaEquiv.symm πX₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qX)
    (hX₂ : SSet.yonedaEquiv.symm πX₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qX) :
    (SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)).obj
        (HomotopyCategory.mk (overcategoryVertex πy₁)) ≅
      HomotopyCategory.mk (overcategoryVertex πX₁) :=
  let hApexEq : φ.inverseImage.app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ (qy ≫ φ.inverseImage)) := by
    rw [← Category.assoc]; exact (SSet.yonedaEquiv_comp _ φ.inverseImage).symm
  let πyF₁ := (πy₁.map φ.inverseImage).ofEq hApexEq rfl
  let πyF₂ := (πy₂.map φ.inverseImage).ofEq hApexEq rfl
  have hqyF : simplicialJoinInr _ _ ≫ (qy ≫ φ.inverseImage) =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y))
        (SSet.const (φ.inverseImage.app (op ⦋0⦌) A.val)) := by
    rw [← Category.assoc, hqy]
    apply coprod.hom_ext
    · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, SSet.const_comp]
    · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, SSet.const_comp]
  have hlimyF : IsLimitDiagram (qy ≫ φ.inverseImage) :=
    φ.leftExact.isLimitDiagram_postcomp (SSet.finite_of_iso twoPointsBoundaryIso.symm) hlimy
  have hyF₁ : SSet.yonedaEquiv.symm πyF₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ (qy ≫ φ.inverseImage) := by
    change SSet.yonedaEquiv.symm (πy₁.map φ.inverseImage).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hy₁, Category.assoc, Category.assoc]
  have hyF₂ : SSet.yonedaEquiv.symm πyF₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ (qy ≫ φ.inverseImage) := by
    change SSet.yonedaEquiv.symm (πy₂.map φ.inverseImage).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hy₂, Category.assoc, Category.assoc]
  have hOvEq : (pointSliceMap φ.inverseImage y).app (op ⦋0⦌) (overcategoryVertex πy₁) =
      overcategoryVertex πyF₁ := by
    rw [pointSliceMap_overcategoryVertex]
    exact congrArg overcategoryVertex (by cases hApexEq; rfl)
  eqToIso ((SSet.mapHomotopyCategory_obj_mk (pointSliceMap φ.inverseImage y) (overcategoryVertex πy₁)).trans
      (congrArg HomotopyCategory.mk hOvEq)) ≪≫
    constantSliceIsoOfIso
      (eqToIso (SSet.mapHomotopyCategory_obj_mk φ.inverseImage A.val).symm ≪≫ eA)
      hqyF hlimyF hyF₁ hyF₂ hqX hlimX hX₁ hX₂

private theorem constantSliceInverseImageIso_comp_proj {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (φ : GeometricMorphism.{u, u + 1} X Y)
    {y : Y _⦋0⦌} {A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (A' : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    {qX : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqX : simplicialJoinInr _ _ ≫ qX =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimX : IsLimitDiagram qX)
    {πX₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πX₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX)) A'.val}
    (hX₁ : SSet.yonedaEquiv.symm πX₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qX)
    (hX₂ : SSet.yonedaEquiv.symm πX₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qX) :
    let πFy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let Φ' := SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)
    let F' := SSet.mapHomotopyCategory φ.inverseImage
    have hX_proj : πFy.obj (HomotopyCategory.mk (overcategoryVertex πX₁)) =
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX)) :=
      (SSet.mapHomotopyCategory_obj_mk _ _).trans
        (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πX₁))
    have hOv_proj : πFy.obj (Φ'.obj (HomotopyCategory.mk (overcategoryVertex πy₁))) =
        F'.obj (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy))) :=
      (congrArg πFy.obj (SSet.mapHomotopyCategory_obj_mk _ _)).trans
        ((SSet.mapHomotopyCategory_obj_mk _ _).trans
          ((congrArg HomotopyCategory.mk (by
            have h1 := ConcreteCategory.congr_hom
              (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋0⦌))
              (overcategoryVertex πy₁)
            exact h1.trans (congrArg (φ.inverseImage.app (op ⦋0⦌))
              (simplicialOvercategoryProjection_overcategoryVertex πy₁)))).trans
            (SSet.mapHomotopyCategory_obj_mk _ _).symm))
    πFy.map (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqX hlimX hX₁ hX₂).hom ≫
      eqToHom hX_proj ≫ homMk πX₂ =
    eqToHom hOv_proj ≫ F'.map (homMk πy₂) ≫ eA.hom := by
  intro πFy Φ' F' hX_proj hOv_proj
  unfold constantSliceInverseImageIso
  dsimp only [Iso.trans_hom, eqToIso.hom]
  rw [πFy.map_comp, Category.assoc]
  have hApexEq : φ.inverseImage.app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ (qy ≫ φ.inverseImage)) := by
    rw [← Category.assoc]; exact (SSet.yonedaEquiv_comp _ φ.inverseImage).symm
  have hproj := constantSliceIsoOfIso_hom_proj
    (eqToIso (SSet.mapHomotopyCategory_obj_mk φ.inverseImage A.val).symm ≪≫ eA)
    (hq₁ := by
      rw [← Category.assoc, hqy]; apply coprod.hom_ext
      · rw [← Category.assoc, coprod.inl_desc, coprod.inl_desc, SSet.const_comp]
      · rw [← Category.assoc, coprod.inr_desc, coprod.inr_desc, SSet.const_comp])
    (hlim₁ := φ.leftExact.isLimitDiagram_postcomp (SSet.finite_of_iso twoPointsBoundaryIso.symm) hlimy)
    (π₁₁ := (πy₁.map φ.inverseImage).ofEq hApexEq rfl)
    (π₁₂ := (πy₂.map φ.inverseImage).ofEq hApexEq rfl)
    (h₁₁ := by
      change SSet.yonedaEquiv.symm (πy₁.map φ.inverseImage).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hy₁, Category.assoc, Category.assoc])
    (h₁₂ := by
      change SSet.yonedaEquiv.symm (πy₂.map φ.inverseImage).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hy₂, Category.assoc, Category.assoc])
    hqX hlimX hX₁ hX₂
  refine (congrArg (πFy.map _ ≫ ·) hproj).trans ?_
  dsimp only [Iso.trans_hom, eqToIso.hom]
  rw [← Category.assoc (homMk _), homMk_map_ofEq_left φ.inverseImage hApexEq πy₂, eqToHom_map]
  simp only [Category.assoc, eqToHom_trans_assoc]
  rfl

private theorem pointSliceMap_projection_map {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (F : Y ⟶ X) (y : Y _⦋0⦌)
    {u v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌}
    (f : HomotopyCategory.mk u ⟶ HomotopyCategory.mk v) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    let Φ := pointSliceMap F y
    let πy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))
    let πFy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const (F.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let hObj (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌) :
        πFy.obj ((SSet.mapHomotopyCategory Φ).obj (HomotopyCategory.mk w)) =
          (SSet.mapHomotopyCategory F).obj (πy.obj (HomotopyCategory.mk w)) :=
      (congrArg πFy.obj (SSet.mapHomotopyCategory_obj_mk _ _)).trans
        ((SSet.mapHomotopyCategory_obj_mk _ _).trans
          ((congrArg HomotopyCategory.mk
            (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F y) (op ⦋0⦌)) w)).trans
            ((SSet.mapHomotopyCategory_obj_mk _ _).symm.trans
              (congrArg (SSet.mapHomotopyCategory F).obj (SSet.mapHomotopyCategory_obj_mk _ _).symm))))
    πFy.map ((SSet.mapHomotopyCategory Φ).map f) =
      eqToHom (hObj u) ≫ (SSet.mapHomotopyCategory F).map (πy.map f) ≫ eqToHom (hObj v).symm := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  intro Φ πy πFy hObj
  let θProj : SSet.mapHomotopyCategory Φ ⋙ πFy ≅ πy ⋙ SSet.mapHomotopyCategory F :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
      eqToIso (congrArg SSet.mapHomotopyCategory (pointSliceMap_projection F y)) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  have hθProj_app (w : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌) :
      θProj.hom.app (HomotopyCategory.mk w) = eqToHom (hObj w) := by
    have key : ∀ (g : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y) ⟶ X)
        (hg : Φ ≫ simplicialOvercategoryProjection _ = g)
        (z : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌),
        (eqToIso (congrArg SSet.mapHomotopyCategory hg)).hom.app (HomotopyCategory.mk z) =
          eqToHom (by subst hg; rfl) := by rintro _ rfl z; rfl
    have hk := key _ (pointSliceMap_projection F y) w
    dsimp only [θProj, IntervalCorrespondence.mapHomotopyCategoryCompIso]
    change 𝟙 _ ≫ (eqToIso (congrArg SSet.mapHomotopyCategory
      (pointSliceMap_projection F y))).hom.app (HomotopyCategory.mk w) ≫ 𝟙 _ = _
    rw [hk, Category.id_comp, Category.comp_id]
    rfl
  have hnat : πFy.map ((SSet.mapHomotopyCategory Φ).map f) ≫ θProj.hom.app (HomotopyCategory.mk v) =
      θProj.hom.app (HomotopyCategory.mk u) ≫ (SSet.mapHomotopyCategory F).map (πy.map f) :=
    θProj.hom.naturality f
  rw [hθProj_app u, hθProj_app v] at hnat
  have h := congrArg (· ≫ eqToHom (hObj v).symm) hnat
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h

private theorem isMonHom_of_representable_square
    {C D E₁ E₂ : Type*} [Category* C] [Category* D] [Category* E₁] [Category* E₂]
    [CartesianMonoidalCategory C] [CartesianMonoidalCategory D]
    [CartesianMonoidalCategory E₁] [CartesianMonoidalCategory E₂]
    (Φ' : C ⥤ D) [PreservesFiniteProducts Φ']
    (F' : E₁ ⥤ E₂) [PreservesFiniteProducts F']
    (πy : C ⥤ E₁) (πFy : D ⥤ E₂) (θProj : Φ' ⋙ πFy ≅ πy ⋙ F')
    {M_y : C} [GrpObj M_y] {M_X : D} [GrpObj M_X]
    {A : E₁} [GrpObj A] {A' : E₂} [GrpObj A']
    (p_y : πy.obj M_y ⟶ A) (p_X : πFy.obj M_X ⟶ A')
    (ψ : Φ'.obj M_y ⟶ M_X) (eA : F'.obj A ⟶ A')
    (heA : letI : F'.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F'
      letI := F'.grpObjObj (G := A); IsMonHom eA)
    (hmul_y : ∀ {W : C} (u v : W ⟶ M_y),
      πy.map (u * v) ≫ p_y = (πy.map u ≫ p_y) * (πy.map v ≫ p_y))
    (hmul_X : ∀ {W : D} (u v : W ⟶ M_X),
      πFy.map (u * v) ≫ p_X = (πFy.map u ≫ p_X) * (πFy.map v ≫ p_X))
    (hinj_X : ∀ {W : D} {u v : W ⟶ M_X},
      πFy.map u ≫ p_X = πFy.map v ≫ p_X → u = v)
    (hψ : πFy.map ψ ≫ p_X = θProj.hom.app M_y ≫ F'.map p_y ≫ eA) :
    letI : Φ'.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Φ'
    letI := Φ'.grpObjObj (G := M_y)
    IsMonHom ψ := by
  let : F'.Monoidal := Functor.Monoidal.ofChosenFiniteProducts F'
  let : Φ'.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Φ'
  let := F'.grpObjObj (G := A)
  let := Φ'.grpObjObj (G := M_y)
  refine isMonHom_of_comp_mul ψ fun {W} a b ↦ hinj_X ?_
  rw [hmul_X]
  have hμ_y : πy.map μ[M_y] ≫ p_y =
      (πy.map (fst M_y M_y) ≫ p_y) * (πy.map (snd M_y M_y) ≫ p_y) := by
    have h := hmul_y (fst M_y M_y) (snd M_y M_y)
    rwa [Hom.mul_def, lift_fst_snd, Category.id_comp] at h
  have hF_mul : F'.map (πy.map μ[M_y]) ≫ F'.map p_y ≫ eA =
      (F'.map (πy.map (fst M_y M_y)) ≫ F'.map p_y ≫ eA) *
      (F'.map (πy.map (snd M_y M_y)) ≫ F'.map p_y ≫ eA) := by
    have h1 := congrArg (fun k ↦ F'.map k ≫ eA) hμ_y
    rw [functor_map_mul_of_preservesFiniteProducts F'] at h1
    have h2 : ∀ {Z : E₂} (x y : Z ⟶ F'.obj A), (x * y) ≫ eA = (x ≫ eA) * (y ≫ eA) := fun x y ↦ by
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, heA.mul_hom, lift_map_assoc]
    rw [h2] at h1
    simpa only [F'.map_comp, Category.assoc] using h1
  have hdist {A₁ B₁ C₁ : E₂} [MonObj C₁] (k : A₁ ⟶ B₁) (x y : B₁ ⟶ C₁) :
      k ≫ (x * y) = (k ≫ x) * (k ≫ y) := by
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
  have hnat (g : M_y ⊗ M_y ⟶ M_y) :
      πFy.map (Φ'.map g) ≫ θProj.hom.app M_y ≫ F'.map p_y ≫ eA =
        θProj.hom.app (M_y ⊗ M_y) ≫ F'.map (πy.map g) ≫ F'.map p_y ≫ eA := by
    have h := θProj.hom.naturality g
    change πFy.map (Φ'.map g) ≫ θProj.hom.app M_y = θProj.hom.app (M_y ⊗ M_y) ≫ F'.map (πy.map g) at h
    rw [← Category.assoc, h, Category.assoc]
  rw [functor_monObjObj_mul_def Φ' a b, πFy.map_comp, Category.assoc, hψ,
    ← Category.assoc (lift a b), πFy.map_comp, Category.assoc, hnat μ[M_y], hF_mul,
    hdist, hdist]
  congr 1
  · rw [← hnat (fst M_y M_y), ← Category.assoc, ← πFy.map_comp, Category.assoc,
      Functor.Monoidal.μ_fst, lift_fst, πFy.map_comp, Category.assoc, hψ]
  · rw [← hnat (snd M_y M_y), ← Category.assoc, ← πFy.map_comp, Category.assoc,
      Functor.Monoidal.μ_snd, lift_snd, πFy.map_comp, Category.assoc, hψ]

private theorem isMonHom_constantSliceInverseImageIso {X Y : SSet.{u + 1}} [X.Quasicategory]
    [Y.Quasicategory] (φ : GeometricMorphism.{u, u + 1} X Y)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory Y.HomotopyCategory]
    {y : Y _⦋0⦌}
    {A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (A' : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    (heA : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
        preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qX : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqX : simplicialJoinInr _ _ ≫ qX =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimX : IsLimitDiagram qX)
    {πX₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πX₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX)) A'.val}
    (hX₁ : SSet.yonedaEquiv.symm πX₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qX)
    (hX₂ : SSet.yonedaEquiv.symm πX₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qX)
    [cartSliceY : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory]
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    letI := constantSliceGrpObj hqy hlimy hy₁ hy₂
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)) :=
      preservesFiniteProducts_pointSliceMap_inverseImage φ y
    letI : (SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := (SSet.mapHomotopyCategory (pointSliceMap φ.inverseImage y)).grpObjObj
      (G := HomotopyCategory.mk (overcategoryVertex πy₁))
    letI := constantSliceGrpObj hqX hlimX hX₁ hX₂
    IsMonHom (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqX hlimX hX₁ hX₂).hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let Φ := pointSliceMap φ.inverseImage y
  let Φ' := SSet.mapHomotopyCategory Φ
  let F' := SSet.mapHomotopyCategory φ.inverseImage
  let πy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y))
  let πFy := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let : PreservesFiniteProducts F' := preservesFiniteProducts_inverseImage φ
  let : PreservesFiniteProducts Φ' := preservesFiniteProducts_pointSliceMap_inverseImage φ y
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let := constantSliceGrpObj hqX hlimX hX₁ hX₂
  let θProj : Φ' ⋙ πFy ≅ πy ⋙ F' :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫
      eqToIso (congrArg SSet.mapHomotopyCategory (pointSliceMap_projection φ.inverseImage y)) ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let p_y : πy.obj (HomotopyCategory.mk (overcategoryVertex πy₁)) ⟶ HomotopyCategory.mk A.val :=
    eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πy₁))) ≫
      homMk πy₂
  let p_X : πFy.obj (HomotopyCategory.mk (overcategoryVertex πX₁)) ⟶ HomotopyCategory.mk A'.val :=
    eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans
      (congrArg HomotopyCategory.mk (simplicialOvercategoryProjection_overcategoryVertex πX₁))) ≫
      homMk πX₂
  refine isMonHom_of_representable_square Φ' F' πy πFy θProj p_y p_X
    (constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqX hlimX hX₁ hX₂).hom eA.hom heA
    (fun u v ↦ constantSliceGrpObj_mul_comp_eq hqy hlimy hy₁ hy₂ u v)
    (fun u v ↦ constantSliceGrpObj_mul_comp_eq hqX hlimX hX₁ hX₂ u v)
    (fun {W} u v huv ↦ (constantSliceRepresentableEquiv hqX hlimX hX₁ hX₂ W).injective (by
      rw [constantSliceRepresentableEquiv_eq, constantSliceRepresentableEquiv_eq]; exact huv)) ?_
  have h1 := constantSliceInverseImageIso_comp_proj φ hqy hlimy hy₁ hy₂ A' eA hqX hlimX hX₁ hX₂
  refine h1.trans ?_
  have hθ : θProj.hom.app (HomotopyCategory.mk (overcategoryVertex πy₁)) =
      eqToHom ((congrArg πFy.obj (SSet.mapHomotopyCategory_obj_mk _ _)).trans
        ((SSet.mapHomotopyCategory_obj_mk _ _).trans
          ((congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
            (congr_app (pointSliceMap_projection φ.inverseImage y) (op ⦋0⦌))
            (overcategoryVertex πy₁))).trans
            ((SSet.mapHomotopyCategory_obj_mk _ _).symm.trans
              (congrArg F'.obj (SSet.mapHomotopyCategory_obj_mk _ _).symm))))) := by
    have key : ∀ (g : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y) ⟶ X)
        (hg : Φ ≫ simplicialOvercategoryProjection _ = g)
        (z : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌),
        (eqToIso (congrArg SSet.mapHomotopyCategory hg)).hom.app (HomotopyCategory.mk z) =
          eqToHom (by subst hg; rfl) := by rintro _ rfl z; rfl
    have hk := key _ (pointSliceMap_projection φ.inverseImage y) (overcategoryVertex πy₁)
    dsimp only [θProj, IntervalCorrespondence.mapHomotopyCategoryCompIso]
    change _ = eqToHom _
    refine (Category.id_comp _).trans ((Category.comp_id _).trans (hk.trans ?_))
    rfl
  dsimp only [p_y]
  rw [hθ, F'.map_comp, eqToHom_map]
  simp only [Category.assoc]
  erw [eqToHom_trans_assoc]

/-- Transport a `GerbeBanding` along any geometric morphism `φ : X ⟶ Y` together with a group
isomorphism `eA : φ.inverseImage(A) ≅ A'` in `hX`. -/
def gerbeBanding_inverseImage {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} X Y)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory Y.HomotopyCategory]
    {m : ℕ} {y : Y _⦋0⦌}
    {A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌} [GrpObj (HomotopyCategory.mk A.val)]
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = coprod.desc (SSet.const y) (SSet.const A.val))
    (hlimy : IsLimitDiagram qy)
    {πy₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) y}
    {πy₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qy)) A.val}
    (hy₁ : SSet.yonedaEquiv.symm πy₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qy)
    (hy₂ : SSet.yonedaEquiv.symm πy₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qy)
    (bandy : GerbeBanding φ.targetTopos m y A hqy hlimy hy₁ hy₂)
    (A' : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A'.val)]
    (eA : (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A'.val)
    (heA : letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
        preservesFiniteProducts_inverseImage φ
      letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
        Functor.Monoidal.ofChosenFiniteProducts _
      letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
      IsMonHom eA.hom)
    {qX : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqX : simplicialJoinInr _ _ ≫ qX =
      coprod.desc (SSet.const (φ.inverseImage.app (op ⦋0⦌) y)) (SSet.const A'.val))
    (hlimX : IsLimitDiagram qX)
    {πX₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX))
      (φ.inverseImage.app (op ⦋0⦌) y)}
    {πX₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qX)) A'.val}
    (hX₁ : SSet.yonedaEquiv.symm πX₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qX)
    (hX₂ : SSet.yonedaEquiv.symm πX₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qX)
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] :
    GerbeBanding φ.sourceTopos m (φ.inverseImage.app (op ⦋0⦌) y) A' hqX hlimX hX₁ hX₂ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌) y) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let Φ := pointSliceMap φ.inverseImage y
  let := bandy.piData.cartSlice
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory Φ) :=
    preservesFiniteProducts_pointSliceMap_inverseImage φ y
  let : (SSet.mapHomotopyCategory Φ).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let piDataX := sphereHomotopyGroupData_inverseImage φ bandy.piData (cartSliceX := cartSliceX)
  let isoConst := constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA hqX hlimX hX₁ hX₂
  let isoFinal : HomotopyCategory.mk piDataX.t ≅ HomotopyCategory.mk (overcategoryVertex πX₁) :=
    (SSet.mapHomotopyCategory Φ).mapIso bandy.iso ≪≫ isoConst
  refine ⟨piDataX, isoFinal, ?_⟩
  let := bandy.piData.grpObj
  let := constantSliceGrpObj hqy hlimy hy₁ hy₂
  let := (SSet.mapHomotopyCategory Φ).grpObjObj (G := HomotopyCategory.mk bandy.piData.t)
  let := (SSet.mapHomotopyCategory Φ).grpObjObj (G := HomotopyCategory.mk (overcategoryVertex πy₁))
  let := constantSliceGrpObj hqX hlimX hX₁ hX₂
  have h1 : IsMonHom ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom) := by
    have := bandy.isMonHom
    exact inferInstance
  have h2 : IsMonHom isoConst.hom :=
    isMonHom_constantSliceInverseImageIso φ hqy hlimy hy₁ hy₂ A' eA heA hqX hlimX hX₁ hX₂
  change IsMonHom ((SSet.mapHomotopyCategory Φ).map bandy.iso.hom ≫ isoConst.hom)
  exact inferInstance

/-- Transport a basepoint-fibre group isomorphism
`iso_u : (slicePullbackFibreFunctor Pu).obj (mk piK.t) ≅ mk A` along any geometric morphism
`φ : X ⟶ Y` via `SlicePullback.areHomotopic_pointSliceMap`. -/
theorem exists_pointIso_inverseImage {X Y : SSet.{u + 1}} [X.Quasicategory] [Y.Quasicategory]
    (φ : GeometricMorphism.{u, u + 1} X Y)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory Y.HomotopyCategory]
    {m : ℕ} (u : ArrowShape.{u + 1} ⟶ Y)
    (ht : IsFinal Y (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (A : (truncatedObjects 0 Y : SSet.{u + 1}) _⦋0⦌) [GrpObj (HomotopyCategory.mk A.val)]
    (piK : SphereHomotopyGroupData φ.targetTopos m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
      HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor φ.targetTopos ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    (PFu : SlicePullback
      (SSet.const (φ.inverseImage.app (op ⦋0⦌)
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))))
      (SSet.const (φ.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (targetPoint ≫ u))))
      (SSet.yonedaEquiv.symm ((edgeOfArrowShape u).map φ.inverseImage).edge))
    [cartSliceX : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌)
        (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory] :
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory φ.inverseImage) :=
      preservesFiniteProducts_inverseImage φ
    letI : (SSet.mapHomotopyCategory φ.inverseImage).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := (SSet.mapHomotopyCategory φ.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)
    let piFK := sphereHomotopyGroupData_inverseImage φ piK (cartSliceX := cartSliceX)
    ∃ iso_Fu : (slicePullbackFibreFunctor PFu).obj (HomotopyCategory.mk piFK.t) ≅
        (SSet.mapHomotopyCategory φ.inverseImage).obj (HomotopyCategory.mk A.val),
      letI := piFK.cartSlice
      letI := piFK.grpObj
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor PFu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor φ.sourceTopos
          (isFinal_inverseImage φ ht) PFu
      letI : (slicePullbackFibreFunctor PFu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor PFu).monObjObj (HomotopyCategory.mk piFK.t)
      IsMonHom iso_Fu.hom := by
  let : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u)) :
      (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const (φ.inverseImage.app (op ⦋0⦌)
      (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let F := φ.inverseImage
  have hHom := Pu.areHomotopic_pointSliceMap F
    (fun _ h ↦ (IsInverseImageFunctor.of_geometricMorphism φ).isPullbackSquare h) rfl PFu
  obtain ⟨θ₀⟩ := hHom.nonempty_mapHomotopyCategory_iso
  let θ : slicePullbackFibreFunctor Pu ⋙ SSet.mapHomotopyCategory F ≅
      SSet.mapHomotopyCategory (pointSliceMap F (SSet.yonedaEquiv (targetPoint ≫ u))) ⋙
        slicePullbackFibreFunctor PFu :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫ θ₀ ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  let piFK := sphereHomotopyGroupData_inverseImage φ piK (cartSliceX := cartSliceX)
  let htX : IsFinal X (F.app (op ⦋0⦌)
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))) :=
    isFinal_inverseImage φ ht
  let iso_Fu : (slicePullbackFibreFunctor PFu).obj (HomotopyCategory.mk piFK.t) ≅
      (SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk A.val) :=
    (θ.app (HomotopyCategory.mk piK.t)).symm ≪≫ (SSet.mapHomotopyCategory F).mapIso iso_u
  refine ⟨iso_Fu, ?_⟩
  let := piK.cartSlice
  let := piK.grpObj
  let : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
    preservesFiniteProducts_slicePullbackFibreFunctor φ.targetTopos ht Pu
  let : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory F) :=
    preservesFiniteProducts_inverseImage φ
  let : (SSet.mapHomotopyCategory F).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory (pointSliceMap F
      (SSet.yonedaEquiv (targetPoint ≫ u)))) :=
    preservesFiniteProducts_pointSliceMap_inverseImage φ (SSet.yonedaEquiv (targetPoint ≫ u))
  let : (SSet.mapHomotopyCategory (pointSliceMap F
      (SSet.yonedaEquiv (targetPoint ≫ u)))).Monoidal :=
    Functor.Monoidal.ofChosenFiniteProducts _
  let : PreservesFiniteProducts (slicePullbackFibreFunctor PFu) :=
    preservesFiniteProducts_slicePullbackFibreFunctor φ.sourceTopos htX PFu
  let : (slicePullbackFibreFunctor PFu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let M := HomotopyCategory.mk piK.t
  let Φ' := SSet.mapHomotopyCategory (pointSliceMap F (SSet.yonedaEquiv (targetPoint ≫ u)))
  let F' := SSet.mapHomotopyCategory F
  let m0 : MonObj ((slicePullbackFibreFunctor PFu).obj (Φ'.obj M)) :=
    @Functor.monObjObj _ _ _ _ _ _ (slicePullbackFibreFunctor PFu) _ (Φ'.obj M) (Φ'.monObjObj M)
  let m1 : MonObj ((Φ' ⋙ slicePullbackFibreFunctor PFu).obj M) :=
    (Φ' ⋙ slicePullbackFibreFunctor PFu).monObjObj M
  let m2 : MonObj ((slicePullbackFibreFunctor Pu ⋙ F').obj M) :=
    (slicePullbackFibreFunctor Pu ⋙ F').monObjObj M
  let m3 : MonObj (F'.obj ((slicePullbackFibreFunctor Pu).obj M)) :=
    @Functor.monObjObj _ _ _ _ _ _ F' _ ((slicePullbackFibreFunctor Pu).obj M)
      ((slicePullbackFibreFunctor Pu).monObjObj M)
  let m4 : MonObj (F'.obj (HomotopyCategory.mk A.val)) :=
    (F'.grpObjObj (G := HomotopyCategory.mk A.val)).toMonObj
  have h1 : @IsMonHom _ _ _ _ _ m0 m1 (𝟙 ((slicePullbackFibreFunctor PFu).obj (Φ'.obj M))) :=
    isMonHom_id_to_comp_monObjObj Φ' (slicePullbackFibreFunctor PFu) M
  have h2 : @IsMonHom _ _ _ _ _ m1 m2 (θ.inv.app M) :=
    isMonHom_natTrans_app_of_monoidal θ.inv M
  have h3 : @IsMonHom _ _ _ _ _ m2 m3 (𝟙 (F'.obj ((slicePullbackFibreFunctor Pu).obj M))) :=
    isMonHom_id_from_comp_monObjObj (slicePullbackFibreFunctor Pu) F' M
  have h4 : @IsMonHom _ _ _ _ _ m3 m4 (F'.map iso_u.hom) := by
    let := (slicePullbackFibreFunctor Pu).monObjObj M
    let := F'.grpObjObj (G := HomotopyCategory.mk A.val)
    exact inferInstance
  have h12 := @instIsMonHomComp _ _ _ _ _ _ m0 m1 m2 _ _ h1 h2
  have h123 := @instIsMonHomComp _ _ _ _ _ _ m0 m2 m3 _ _ h12 h3
  have h1234 := @instIsMonHomComp _ _ _ _ _ _ m0 m3 m4 _ _ h123 h4
  have hEq :
      (((𝟙 _ ≫ θ.inv.app M) ≫ 𝟙 _) ≫ F'.map iso_u.hom) = iso_Fu.hom := by
    simp only [Category.id_comp, Category.comp_id]
    rfl
  exact hEq ▸ h1234

end ConstantSliceAndBandingBaseChange

/-! ## Section 3: Slice constant group object, canonical section `α`, and basepoint `iso_α` -/

section SliceConstantGroupAndSectionBaseChange

/-- Two `GrpObj` structures on the same object of a Cartesian monoidal category for which `𝟙 X`
is a monoid homomorphism are equal. -/
theorem grpObj_eq_of_isMonHom_id {C : Type*} [Category C] [CartesianMonoidalCategory C] {X : C}
    (g₁ g₂ : GrpObj X)
    (h : @IsMonHom _ _ _ X X g₁.toMonObj g₂.toMonObj (𝟙 X)) :
    g₁ = g₂ := by
  have hone : g₁.one = g₂.one := by
    have h1 := @IsMonHom.one_hom _ _ _ X X g₁.toMonObj g₂.toMonObj (𝟙 X) h
    simpa only [Category.comp_id] using h1
  have hmul : g₁.mul = g₂.mul := by
    have h1 := @IsMonHom.mul_hom _ _ _ X X g₁.toMonObj g₂.toMonObj (𝟙 X) h
    simpa only [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] using h1
  have hinv : g₁.inv = g₂.inv := by
    let : GrpObj X := g₂
    have hL : lift g₁.inv (𝟙 X) ≫ μ[X] = toUnit X ≫ η[X] := by
      change lift g₁.inv (𝟙 X) ≫ g₂.mul = toUnit X ≫ g₂.one
      rw [← hmul, ← hone]
      exact g₁.left_inv
    have hR : lift (𝟙 X) ι[X] ≫ μ[X] = toUnit X ≫ η[X] := g₂.right_inv
    have h1 : g₁.inv = lift g₁.inv (toUnit X ≫ η[X]) ≫ μ[X] := by
      have hunit : lift g₁.inv (toUnit X ≫ η[X]) = (ρ_ X).inv ≫ (g₁.inv ⊗ₘ η[X]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc]
      rw [hunit, Category.assoc, tensorHom_def, Category.assoc, MonObj.mul_one,
        ← Category.assoc, show ((ρ_ X).inv ≫ g₁.inv ▷ 𝟙_ C) ≫ (ρ_ X).hom = g₁.inv by
          rw [Category.assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc]]
    have h2 : lift g₁.inv (toUnit X ≫ η[X]) ≫ μ[X] =
        lift g₁.inv (lift (𝟙 X) ι[X] ≫ μ[X]) ≫ μ[X] := by
      rw [← hR]
    have h3 : lift g₁.inv (lift (𝟙 X) ι[X] ≫ μ[X]) ≫ μ[X] =
        lift (lift g₁.inv (𝟙 X) ≫ μ[X]) ι[X] ≫ μ[X] := by
      have hα : lift g₁.inv (lift (𝟙 X) ι[X] ≫ μ[X]) =
          lift (lift g₁.inv (𝟙 X)) ι[X] ≫ (α_ X X X).hom ≫ (X ◁ μ[X]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [← Category.assoc]
      have hβ : lift (lift g₁.inv (𝟙 X) ≫ μ[X]) ι[X] =
          lift (lift g₁.inv (𝟙 X)) ι[X] ≫ (μ[X] ▷ X) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hα, hβ, Category.assoc, Category.assoc, Category.assoc, ← MonObj.mul_assoc]
    have h4 : lift (lift g₁.inv (𝟙 X) ≫ μ[X]) ι[X] ≫ μ[X] =
        lift (toUnit X ≫ η[X]) ι[X] ≫ μ[X] := by
      rw [hL]
    have h5 : lift (toUnit X ≫ η[X]) ι[X] ≫ μ[X] = ι[X] := by
      have hunit : lift (toUnit X ≫ η[X]) ι[X] = (λ_ X).inv ≫ (η[X] ⊗ₘ ι[X]) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp [Category.assoc]
        · simp [Category.assoc]
      rw [hunit, Category.assoc, tensorHom_def', Category.assoc, MonObj.one_mul,
        ← Category.assoc, show ((λ_ X).inv ≫ 𝟙_ C ◁ ι[X]) ≫ (λ_ X).hom = ι[X] by
          rw [Category.assoc, leftUnitor_naturality, Iso.inv_hom_id_assoc]]
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
  rcases g₁ with @⟨m₁, i₁, li₁, ri₁⟩
  rcases g₂ with @⟨m₂, i₂, li₂, ri₂⟩
  cases m₁
  cases m₂
  dsimp only at hone hmul hinv
  subst hone hmul hinv
  rfl

/-- Any morphism between group objects in a Cartesian monoidal category preserving multiplication
automatically preserves the unit, hence is `IsMonHom`. -/
private theorem isMonHom_of_mul_hom {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G H : C} [GrpObj G] [GrpObj H] (f : G ⟶ H)
    (hmul : μ[G] ≫ f = (f ⊗ₘ f) ≫ μ[H]) :
    IsMonHom f := by
  refine ⟨?_, hmul⟩
  let u : 𝟙_ C ⟶ H := η[G] ≫ f
  have hidem : lift u u ≫ μ[H] = u := by
    have h1 : lift u u = lift η[G] η[G] ≫ (f ⊗ₘ f) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [u]
    rw [h1, Category.assoc, ← hmul, ← Category.assoc]
    have h2 : lift η[G] η[G] ≫ μ[G] = η[G] := by
      have h3 : lift η[G] η[G] = (λ_ (𝟙_ C)).inv ≫ (η[G] ⊗ₘ η[G]) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [h3, Category.assoc, tensorHom_def', Category.assoc, MonObj.one_mul,
        show (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ η[G]) ≫ (λ_ G).hom = η[G] by
          rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]]
    rw [h2]
  have hcancel : lift u (u ≫ ι[H]) ≫ μ[H] = η[H] := by
    rw [show lift u (u ≫ ι[H]) = u ≫ lift (𝟙 H) ι[H] by
      apply CartesianMonoidalCategory.hom_ext <;> simp, Category.assoc, GrpObj.right_inv,
      ← Category.assoc, show u ≫ toUnit H = 𝟙 (𝟙_ C) from toUnit_unique _ _, Category.id_comp]
  have hstep1 : u = lift u (toUnit (𝟙_ C) ≫ η[H]) ≫ μ[H] := by
    have h1 : lift u (toUnit (𝟙_ C) ≫ η[H]) = (ρ_ (𝟙_ C)).inv ≫ (u ⊗ₘ η[H]) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [h1, Category.assoc, tensorHom_def, Category.assoc, MonObj.mul_one,
      show (ρ_ (𝟙_ C)).inv ≫ (u ▷ 𝟙_ C) ≫ (ρ_ H).hom = u by
        rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]]
  have hstep2 : toUnit (𝟙_ C) ≫ η[H] = lift u (u ≫ ι[H]) ≫ μ[H] := by
    rw [hcancel, show toUnit (𝟙_ C) = 𝟙 (𝟙_ C) from toUnit_unique _ _, Category.id_comp]
  have hstep3 : lift u (lift u (u ≫ ι[H]) ≫ μ[H]) ≫ μ[H] =
      lift (lift u u ≫ μ[H]) (u ≫ ι[H]) ≫ μ[H] := by
    have hα : lift u (lift u (u ≫ ι[H]) ≫ μ[H]) =
        lift (lift u u) (u ≫ ι[H]) ≫ (α_ H H H).hom ≫ (H ◁ μ[H]) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [← Category.assoc]
    have hβ : lift (lift u u ≫ μ[H]) (u ≫ ι[H]) =
        lift (lift u u) (u ≫ ι[H]) ≫ (μ[H] ▷ H) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hα, hβ, Category.assoc, Category.assoc, Category.assoc, ← MonObj.mul_assoc,
      Category.assoc]
  exact hstep1.trans ((by rw [hstep2] : _ = lift u (lift u (u ≫ ι[H]) ≫ μ[H]) ≫ μ[H]).trans
    (hstep3.trans (by rw [hidem, hcancel])))

/-- Canonical isomorphism `πS^*(A) ≅ S × A` in `h(X_{/S})` induced by the adjunction
`π_S! ⊣ πS.inverseImage`. -/
def sliceInverseImageConstantIso {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {A : X _⦋0⦌}
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory πS.inverseImage).obj (HomotopyCategory.mk A) ≅
      HomotopyCategory.mk (overcategoryVertex πS₁) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hAdj : SSet.mapHomotopyCategory (simplicialOvercategoryProjection
      (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) ⊣
      SSet.mapHomotopyCategory πS.inverseImage :=
    adjS.nonempty_adjunction.some
  let π_S! := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F := SSet.mapHomotopyCategory πS.inverseImage
  let pS : π_S!.obj (HomotopyCategory.mk (overcategoryVertex πS₁)) ⟶ HomotopyCategory.mk A :=
    eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫ homMk πS₂
  let hom : F.obj (HomotopyCategory.mk A) ⟶ HomotopyCategory.mk (overcategoryVertex πS₁) :=
    (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂ (F.obj (HomotopyCategory.mk A))).symm
      (hAdj.counit.app (HomotopyCategory.mk A))
  let inv : HomotopyCategory.mk (overcategoryVertex πS₁) ⟶ F.obj (HomotopyCategory.mk A) :=
    hAdj.homEquiv (HomotopyCategory.mk (overcategoryVertex πS₁)) (HomotopyCategory.mk A) pS
  have hhom_p : π_S!.map hom ≫ pS = hAdj.counit.app (HomotopyCategory.mk A) := by
    have h := (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂
      (F.obj (HomotopyCategory.mk A))).apply_symm_apply (hAdj.counit.app (HomotopyCategory.mk A))
    rw [constantSliceRepresentableEquiv_eq] at h
    exact h
  have hinv_c : π_S!.map inv ≫ hAdj.counit.app (HomotopyCategory.mk A) = pS :=
    (hAdj.homEquiv_symm_apply _ _ inv).symm.trans (by
      dsimp only [inv]; exact (hAdj.homEquiv _ _).symm_apply_apply pS)
  exact
    { hom := hom
      inv := inv
      hom_inv_id := (hAdj.homEquiv _ _).symm.injective (by
        rw [hAdj.homEquiv_symm_apply, hAdj.homEquiv_symm_apply, CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc, hinv_c, hhom_p])
      inv_hom_id := (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂ _).injective (by
        rw [constantSliceRepresentableEquiv_eq, constantSliceRepresentableEquiv_eq,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, Category.id_comp,
          Category.assoc, hhom_p, hinv_c]) }

/-- Defining projection equation of `sliceInverseImageConstantIso`. -/
theorem sliceInverseImageConstantIso_hom_proj {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {A : X _⦋0⦌}
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection
        (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        (sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
      eqToHom (congrArg HomotopyCategory.mk
        (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫
      homMk πS₂ =
    adjS.nonempty_adjunction.some.counit.app (HomotopyCategory.mk A) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  dsimp only [sliceInverseImageConstantIso]
  have h := (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂ _).apply_symm_apply
    (adjS.nonempty_adjunction.some.counit.app (HomotopyCategory.mk A))
  rw [constantSliceRepresentableEquiv_eq] at h
  exact h

/-- `sliceInverseImageConstantIso` is a monoid-object isomorphism from `πS^*(A)` to
`constantSliceGrpObj` on `S × A`. -/
theorem isMonHom_sliceInverseImageConstantIso {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [cartSliceS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : PreservesFiniteProducts (SSet.mapHomotopyCategory πS.inverseImage) :=
      preservesFiniteProducts_inverseImage πS
    letI : (SSet.mapHomotopyCategory πS.inverseImage).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    letI := (SSet.mapHomotopyCategory πS.inverseImage).grpObjObj (G := HomotopyCategory.mk A)
    letI := constantSliceGrpObj hqS hlimS hS₁ hS₂
    IsMonHom (sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hAdj := adjS.nonempty_adjunction.some
  let π_S! := SSet.mapHomotopyCategory (simplicialOvercategoryProjection
    (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F := SSet.mapHomotopyCategory πS.inverseImage
  let : PreservesFiniteProducts F := preservesFiniteProducts_inverseImage πS
  let : F.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let := F.grpObjObj (G := HomotopyCategory.mk A)
  let := constantSliceGrpObj hqS hlimS hS₁ hS₂
  let s := (sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom
  let pS : π_S!.obj (HomotopyCategory.mk (overcategoryVertex πS₁)) ⟶ HomotopyCategory.mk A :=
    eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex πS₁)) ≫ homMk πS₂
  have hs_proj : π_S!.map s ≫ pS = hAdj.counit.app (HomotopyCategory.mk A) :=
    sliceInverseImageConstantIso_hom_proj πS adjS hqS hlimS hS₁ hS₂
  have hinj : ∀ {W : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
      (u v : W ⟶ HomotopyCategory.mk (overcategoryVertex πS₁)),
      π_S!.map u ≫ pS = π_S!.map v ≫ pS → u = v := fun u v huv ↦
    (constantSliceRepresentableEquiv hqS hlimS hS₁ hS₂ _).injective (by
      rw [constantSliceRepresentableEquiv_eq, constantSliceRepresentableEquiv_eq]; exact huv)
  apply isMonHom_of_mul_hom
  apply hinj
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, hs_proj]
  have hR : π_S!.map (s ⊗ₘ s) ≫ π_S!.map μ[HomotopyCategory.mk (overcategoryVertex πS₁)] ≫ pS =
      lift (π_S!.map (fst (F.obj (HomotopyCategory.mk A)) (F.obj (HomotopyCategory.mk A))) ≫
          hAdj.counit.app (HomotopyCategory.mk A))
        (π_S!.map (snd (F.obj (HomotopyCategory.mk A)) (F.obj (HomotopyCategory.mk A))) ≫
          hAdj.counit.app (HomotopyCategory.mk A)) ≫
        μ[HomotopyCategory.mk A] := by
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hss : (s ⊗ₘ s) = lift (fst _ _ ≫ s) (snd _ _ ≫ s) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, tensorHom_fst]
      · rw [lift_snd, tensorHom_snd]
    rw [hss]
    have hmul := constantSliceGrpObj_mul_comp_eq hqS hlimS hS₁ hS₂
      (fst (F.obj (HomotopyCategory.mk A)) (F.obj (HomotopyCategory.mk A)) ≫ s)
      (snd (F.obj (HomotopyCategory.mk A)) (F.obj (HomotopyCategory.mk A)) ≫ s)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc,
      Category.assoc, hs_proj] at hmul
    exact hmul
  rw [Category.assoc, hR]
  change π_S!.map (Functor.LaxMonoidal.μ F (HomotopyCategory.mk A) (HomotopyCategory.mk A) ≫
      F.map μ[HomotopyCategory.mk A]) ≫ hAdj.counit.app (HomotopyCategory.mk A) = _
  rw [CategoryTheory.Functor.map_comp, Category.assoc]
  have hnat_mul : π_S!.map (F.map μ[HomotopyCategory.mk A]) ≫
      hAdj.counit.app (HomotopyCategory.mk A) =
      hAdj.counit.app (HomotopyCategory.mk A ⊗ HomotopyCategory.mk A) ≫
        μ[HomotopyCategory.mk A] :=
    hAdj.counit.naturality μ[HomotopyCategory.mk A]
  rw [hnat_mul, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · erw [CartesianMonoidalCategory.lift_fst]
    rw [Category.assoc]
    have hnat_fst : hAdj.counit.app (HomotopyCategory.mk A ⊗ HomotopyCategory.mk A) ≫
        fst (HomotopyCategory.mk A) (HomotopyCategory.mk A) =
        π_S!.map (F.map (fst (HomotopyCategory.mk A) (HomotopyCategory.mk A))) ≫
          hAdj.counit.app (HomotopyCategory.mk A) :=
      (hAdj.counit.naturality (fst (HomotopyCategory.mk A) (HomotopyCategory.mk A))).symm
    rw [hnat_fst, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_fst]
  · erw [CartesianMonoidalCategory.lift_snd]
    rw [Category.assoc]
    have hnat_snd : hAdj.counit.app (HomotopyCategory.mk A ⊗ HomotopyCategory.mk A) ≫
        snd (HomotopyCategory.mk A) (HomotopyCategory.mk A) =
        π_S!.map (F.map (snd (HomotopyCategory.mk A) (HomotopyCategory.mk A))) ≫
          hAdj.counit.app (HomotopyCategory.mk A) :=
      (hAdj.counit.naturality (snd (HomotopyCategory.mk A) (HomotopyCategory.mk A))).symm
    rw [hnat_snd, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Functor.Monoidal.μ_snd]

/-- The constant slice object `S × A` (`overcategoryVertex πS₁`) is unconditionally `0`-truncated
in `X_{/S}` for any `0`-truncated object `A` of `X` and any object `S` of `X`. -/
theorem isTruncatedObject_overcategoryVertex_constantSlice_of_adj {X : SSet.{u + 1}} [X.Quasicategory]
    {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsTruncatedObject 0 (overcategoryVertex πS₁) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (isTruncatedObject_iff_of_iso
    ((eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val)).symm ≪≫
      sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).symm 0).2
    (πS.isTruncatedObject_inverseImage 0 A.val (isTruncatedObject_zero_val A))

/-- The vertex `S × A` as an object of `truncatedObjects 0 (X_{/S})`. -/
def constantSliceTruncatedVertex {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌ :=
  letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  ⟨overcategoryVertex πS₁, (mem_fullSubcategory_obj_zero _ _).2
    (isTruncatedObject_overcategoryVertex_constantSlice_of_adj πS adjS A hqS hlimS hS₁ hS₂)⟩

theorem constantSliceTruncatedVertex_val {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS) :
    (constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂).val = overcategoryVertex πS₁ := by
  rfl

/-- General transport of `grpObjOfDiscreteIso` across an isomorphism `e₂ : A₁ ≅ A₂` in
`discreteObjectsCategory Z`: if `I(e₂.hom)` is `IsMonHom` into `g₂`, then
`grpObjOfDiscreteIso hZ A₂ G (e₁ ≪≫ e₂) = g₂`. -/
private theorem grpObjOfDiscreteIso_comp_eq {Z : SSet.{u + 1}} [Z.Quasicategory]
    (hZ : IsInfinityTopos.{u, u + 1} Z)
    [CartesianMonoidalCategory Z.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory Z)]
    (G : Grp (discreteObjectsCategory Z))
    (A₁ A₂ : (truncatedObjects 0 Z : SSet.{u + 1}) _⦋0⦌)
    (e₁ : G.X ≅ HomotopyCategory.mk A₁)
    (e₂ : HomotopyCategory.mk A₁ ≅ HomotopyCategory.mk A₂)
    (g₂ : GrpObj (HomotopyCategory.mk A₂.val))
    (h : @IsMonHom _ _ _ (HomotopyCategory.mk A₁.val) (HomotopyCategory.mk A₂.val)
        (grpObjOfDiscreteIso hZ A₁ G e₁).toMonObj g₂.toMonObj
        ((discreteObjectsInclusion Z).map e₂.hom)) :
    grpObjOfDiscreteIso hZ A₂ G (e₁ ≪≫ e₂) = g₂ := by
  let I := discreteObjectsInclusion Z
  let : PreservesFiniteProducts I :=
    preservesFiniteProducts_discreteObjectsInclusion hZ.connectivityAmbient.admitsFiniteColimits_op
  let : I.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let g₁ := grpObjOfDiscreteIso hZ A₂ G (e₁ ≪≫ e₂)
  apply grpObj_eq_of_isMonHom_id g₁ g₂
  let mG : MonObj (I.obj G.X) := I.monObjObj G.X
  let m₁ : MonObj (HomotopyCategory.mk A₁.val) := (grpObjOfDiscreteIso hZ A₁ G e₁).toMonObj
  let fHom1 : I.obj G.X ⟶ HomotopyCategory.mk A₁.val := I.map e₁.hom
  let fHom : I.obj G.X ⟶ HomotopyCategory.mk A₂.val := I.map (e₁ ≪≫ e₂).hom
  let fInv : HomotopyCategory.mk A₂.val ⟶ I.obj G.X := I.map (e₁ ≪≫ e₂).inv
  have hG1 : @IsMonHom _ _ _ _ _ mG m₁ fHom1 :=
    isMonHom_grpObjOfDiscreteIso hZ A₁ G e₁
  have hG2 : @IsMonHom _ _ _ _ _ mG g₁.toMonObj fHom :=
    isMonHom_grpObjOfDiscreteIso hZ A₂ G (e₁ ≪≫ e₂)
  have hLR : fHom ≫ fInv = 𝟙 (I.obj G.X) :=
    (I.mapIso (e₁ ≪≫ e₂)).hom_inv_id
  have hRL : fInv ≫ fHom = 𝟙 (HomotopyCategory.mk A₂.val) :=
    (I.mapIso (e₁ ≪≫ e₂)).inv_hom_id
  have hInv : @IsMonHom _ _ _ _ _ g₁.toMonObj mG fInv := by
    refine @IsMonHom.mk _ _ _ _ _ g₁.toMonObj mG fInv ?_ ?_
    · have h1 : mG.one ≫ fHom = g₁.one := @IsMonHom.one_hom _ _ _ _ _ mG g₁.toMonObj fHom hG2
      change g₁.one ≫ fInv = mG.one
      rw [← h1, Category.assoc, hLR, Category.comp_id]
    · have h1 : mG.mul ≫ fHom = (fHom ⊗ₘ fHom) ≫ g₁.mul :=
        @IsMonHom.mul_hom _ _ _ _ _ mG g₁.toMonObj fHom hG2
      change g₁.mul ≫ fInv = (fInv ⊗ₘ fInv) ≫ mG.mul
      have h2 := congrArg ((fInv ⊗ₘ fInv) ≫ · ≫ fInv) h1
      rw [Category.assoc mG.mul fHom fInv, hLR, Category.comp_id,
        Category.assoc (fHom ⊗ₘ fHom) g₁.mul fInv, ← Category.assoc (fInv ⊗ₘ fInv) (fHom ⊗ₘ fHom),
        tensorHom_comp_tensorHom, hRL, tensorHom_id, id_whiskerRight, Category.id_comp] at h2
      exact h2.symm
  have hG2' : @IsMonHom _ _ _ _ _ mG g₂.toMonObj fHom := by
    have hcomp := @instIsMonHomComp _ _ _ _ _ _ mG m₁ g₂.toMonObj _ _ hG1 h
    have heq : fHom1 ≫ I.map e₂.hom = fHom :=
      (CategoryTheory.Functor.map_comp I e₁.hom e₂.hom).symm
    exact heq ▸ hcomp
  exact hRL ▸ @instIsMonHomComp _ _ _ _ _ _ g₁.toMonObj mG g₂.toMonObj _ _ hInv hG2'

/-- General fully-faithful preimage in `discreteObjectsCategory Z` with its immediate image law. -/
private def discretePreimageIso {Z : SSet.{u + 1}} [Z.Quasicategory]
    {A₁ A₂ : (truncatedObjects 0 Z : SSet.{u + 1}) _⦋0⦌}
    (e : HomotopyCategory.mk A₁.val ≅ HomotopyCategory.mk A₂.val) :
    HomotopyCategory.mk A₁ ≅ HomotopyCategory.mk A₂ :=
  ((isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 Z)).ordinary.some).preimageIso e

private theorem discreteObjectsInclusion_map_discretePreimageIso {Z : SSet.{u + 1}} [Z.Quasicategory]
    {A₁ A₂ : (truncatedObjects 0 Z : SSet.{u + 1}) _⦋0⦌}
    (e : HomotopyCategory.mk A₁.val ≅ HomotopyCategory.mk A₂.val) :
    (discreteObjectsInclusion Z).map (discretePreimageIso e).hom = e.hom := by
  let ff := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 Z)).ordinary.some
  exact ff.map_preimage (X := HomotopyCategory.mk A₁) (Y := HomotopyCategory.mk A₂) e.hom

/-- The discrete-category step `A_X ≅ A_S` comparing `πS^*(A)` with `S × A`. -/
private def constantSliceDiscreteIsoStep {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk ((discreteInverseImageMap πS).app (op ⦋0⦌) A) ≅ HomotopyCategory.mk A_S :=
  letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  discretePreimageIso
    (eqToIso (congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val πS A)) ≪≫
      (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val)).symm ≪≫
      sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
      eqToIso (congrArg HomotopyCategory.mk hAS.symm))

/-- Lift `sliceInverseImageConstantIso` to an isomorphism in `discreteObjectsCategory (X_{/S})`
from `(commGrpInverseImage πS A_comm).X` to `HomotopyCategory.mk A_S` for any discrete vertex
`A_S` with `A_S.val = overcategoryVertex πS₁`. -/
def constantSliceDiscreteIso {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    [BraidedCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    (commGrpInverseImage πS A_comm).X ≅ HomotopyCategory.mk A_S :=
  letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  ((discreteInverseImageFunctor πS).mapIso U_A_iso :
      (commGrpInverseImage πS A_comm).X ≅ HomotopyCategory.mk ((discreteInverseImageMap πS).app (op ⦋0⦌) A)) ≪≫
    constantSliceDiscreteIsoStep πS adjS A hqS hlimS hS₁ hS₂ A_S hAS

/-- The `GrpObj` on `A_S` (`A_S.val = overcategoryVertex πS₁`) transported from
`commGrpInverseImage πS A_comm` along `constantSliceDiscreteIso` is equal to
`constantSliceGrpObj` (equipped with `grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso`). -/
theorem grpObjOfDiscreteIso_constantSlice_eq {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    [BraidedCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
      (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS) =
    (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let A_X : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌ :=
    (discreteInverseImageMap πS).app (op ⦋0⦌) A
  let e₁ : (commGrpInverseImage πS A_comm).X ≅ HomotopyCategory.mk A_X :=
    (discreteInverseImageFunctor πS).mapIso U_A_iso
  let e_AX_AS : HomotopyCategory.mk A_X ≅ HomotopyCategory.mk A_S :=
    constantSliceDiscreteIsoStep πS adjS A hqS hlimS hS₁ hS₂ A_S hAS
  let g₂ : GrpObj (HomotopyCategory.mk A_S.val) := hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  refine grpObjOfDiscreteIso_comp_eq πS.sourceTopos (commGrpInverseImage πS A_comm).toGrp
    A_X A_S e₁ e_AX_AS g₂ ?_
  have hMap : (discreteObjectsInclusion _).map e_AX_AS.hom =
      eqToHom ((congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val πS A)).trans
        (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val).symm) ≫
      ((sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hAS.symm)) := by
    have hm := discreteObjectsInclusion_map_discretePreimageIso
      (eqToIso (congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val πS A)) ≪≫
        (eqToIso (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val)).symm ≪≫
        sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
        eqToIso (congrArg HomotopyCategory.mk hAS.symm))
    change (discreteObjectsInclusion _).map e_AX_AS.hom = _ at hm
    rw [hm]
    simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc]
    rfl
  rw [hMap]
  -- Now compose the inverse of `isMonHom_grpObjOfDiscreteIso_inverseImage` with `isMonHom_sliceInverseImageConstantIso`!
  let : PreservesFiniteProducts (SSet.mapHomotopyCategory πS.inverseImage) :=
    preservesFiniteProducts_inverseImage πS
  let : (SSet.mapHomotopyCategory πS.inverseImage).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let mAX := (grpObjOfDiscreteIso πS.sourceTopos A_X (commGrpInverseImage πS A_comm).toGrp e₁).toMonObj
  let mFA := ((SSet.mapHomotopyCategory πS.inverseImage).grpObjObj (G := HomotopyCategory.mk A.val)).toMonObj
  have h1 : @IsMonHom _ _ _ _ _ mAX mFA
      (eqToHom ((congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val πS A)).trans
        (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val).symm)) := by
    have hFA_AX : @IsMonHom _ _ _ _ _ mFA mAX
        (eqToHom (show (SSet.mapHomotopyCategory πS.inverseImage).obj (HomotopyCategory.mk A.val) =
          HomotopyCategory.mk A_X.val from
            (SSet.mapHomotopyCategory_obj_mk πS.inverseImage A.val).trans
              (congrArg HomotopyCategory.mk (discreteInverseImageMap_app_val πS A).symm))) :=
      isMonHom_grpObjOfDiscreteIso_inverseImage πS A A_comm U_A_iso
    have hKey : ∀ {a b : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory}
        (hab : a = b) (ma : MonObj a) (mb : MonObj b),
        @IsMonHom _ _ _ a b ma mb (eqToHom hab) → @IsMonHom _ _ _ b a mb ma (eqToHom hab.symm) := by
      rintro a _ rfl ma mb h
      refine @IsMonHom.mk _ _ _ a a mb ma (eqToHom rfl) ?_ ?_
      · have h1 := @IsMonHom.one_hom _ _ _ a a ma mb (eqToHom rfl) h
        simp only [eqToHom_refl, Category.comp_id] at h1 ⊢; exact h1.symm
      · have h1 := @IsMonHom.mul_hom _ _ _ a a ma mb (eqToHom rfl) h
        simp only [eqToHom_refl, Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp] at h1 ⊢
        exact h1.symm
    exact hKey _ mFA mAX hFA_AX
  have h2 : @IsMonHom _ _ _ _ _ mFA g₂.toMonObj
      ((sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
        eqToHom (congrArg HomotopyCategory.mk hAS.symm)) := by
    have key : ∀ (v : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
        (hv : v = overcategoryVertex πS₁),
        @IsMonHom _ _ _ _ _ mFA (hv.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂).toMonObj
          ((sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂).hom ≫
            eqToHom (congrArg HomotopyCategory.mk hv.symm)) := by
      rintro _ rfl
      rw [eqToHom_refl, Category.comp_id]
      exact isMonHom_sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂
    exact key A_S.val hAS
  exact @instIsMonHomComp _ _ _ _ _ _ mAX mFA g₂.toMonObj _ _ h1 h2

/-- Transport the pointed Eilenberg–Mac Lane object `u : 1_X ⟶ K` and its basepoint-fibre group
isomorphism `iso_u : u^*(π_{m+1} K) ≅ A` along `πS : X_{/S} ⟶ X` to a canonical section
`α : id_S ⟶ πS^*(K)` in `X_{/S}` with strict source `overcategoryVertex (Edge.id S)` and
compatible basepoint-fibre group isomorphism `iso_α : α^*(π_{m+1}(πS^* K)) ≅ A_S`. -/
theorem exists_canonicalSliceSection_and_pointIso {X : SSet.{u + 1}} [X.Quasicategory] {S : X _⦋0⦌}
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [cartSliceS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    [BraidedCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    {m : ℕ} (u : ArrowShape.{u + 1} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (UndercategoryMappingFiber.targetPoint ≫ u)))
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (piK : SphereHomotopyGroupData πS.targetTopos m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
      HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.targetTopos ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    [cartSliceKS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌)
        (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory] :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
      (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
    ∃ (α : ArrowShape.{u + 1} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (ht_α : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (_hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
      (piK_S : SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
      (Pα : SlicePullback
        (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
        (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
        (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
      (iso_α : (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val),
      UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)) ∧
      targetPoint ≫ α =
        SSet.const (πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (targetPoint ≫ u))) ∧
      (letI := piK_S.cartSlice
       letI := piK_S.grpObj
       letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
         preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos ht_α Pα
       letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
       letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
       IsMonHom iso_α.hom) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let grpA : GrpObj (HomotopyCategory.mk A.val) := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let t_S := overcategoryVertex (Edge.id S)
  let t_Fu := πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u))
  let K_S := πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (targetPoint ≫ u))
  have ht_S : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) t_S :=
    isFinal_overcategoryVertex_id S
  have ht_Fu : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) t_Fu :=
    isFinal_inverseImage πS ht
  have hK_S : IsGerbe (m + 1) K_S := isGerbe_inverseImage πS hu
  have hTermS : IsTerminal (HomotopyCategory.mk t_S) :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 ht_S).isTerminal_homotopyCategory.some
  have hTermFu : IsTerminal (HomotopyCategory.mk t_Fu) :=
    ((SimplicialMap.isHFinal_iff_isFinal _).2 ht_Fu).isTerminal_homotopyCategory.some
  let iso_t : HomotopyCategory.mk t_S ≅ HomotopyCategory.mk t_Fu :=
    hTermS.uniqueUpToIso hTermFu
  obtain ⟨e_t, he_t_eq⟩ : ∃ e_t : Edge t_S t_Fu, homMk e_t = iso_t.hom :=
    exists_edge_of_homotopyCategory_hom iso_t.hom
  have he_t_iso : IsIso (homMk e_t) := he_t_eq.symm ▸ inferInstance
  let e_Fu : Edge t_Fu K_S := (edgeOfArrowShape u).map πS.inverseImage
  obtain ⟨e_α, he_α⟩ : ∃ e_α : Edge t_S K_S, homMk e_α = homMk e_t ≫ homMk e_Fu :=
    exists_edge_of_homotopyCategory_hom (homMk e_t ≫ homMk e_Fu)
  let α : ArrowShape.{u + 1} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    arrowShapeIso.hom ≫ SSet.yonedaEquiv.symm e_α.edge
  have hα_src_eq : SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α) = t_S := by
    dsimp only [α]
    rw [← Category.assoc, sourcePoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e_α.src_eq]
  have hα_tgt_eq : SSet.yonedaEquiv (targetPoint ≫ α) = K_S := by
    dsimp only [α]
    rw [← Category.assoc, targetPoint_arrowShapeIso, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, e_α.tgt_eq]
  have hα_src : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const t_S := by
    apply SSet.yonedaEquiv.injective
    rw [hα_src_eq, SSet.yonedaEquiv_const]
  have hα_tgt : targetPoint ≫ α = SSet.const K_S := by
    apply SSet.yonedaEquiv.injective
    rw [hα_tgt_eq, SSet.yonedaEquiv_const]
  have ht_α : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) :=
    hα_src_eq.symm ▸ ht_S
  have hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)) :=
    hα_tgt_eq.symm ▸ hK_S
  have hEdge_α : (edgeOfArrowShape α).edge = e_α.edge := by
    rw [edgeOfArrowShape_edge]
    dsimp only [α]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp, Equiv.apply_symm_apply]
  let piK_S0 : SphereHomotopyGroupData πS.sourceTopos m K_S :=
    sphereHomotopyGroupData_inverseImage πS piK (cartSliceX := cartSliceKS)
  let PFu : SlicePullback (SSet.const t_Fu) (SSet.const K_S) (SSet.yonedaEquiv.symm e_Fu.edge) :=
    (nonempty_slicePullback πS.sourceTopos.connectivityAmbient.isCartesianFibration e_Fu).some
  obtain ⟨iso_Fu, hiso_Fu⟩ := exists_pointIso_inverseImage πS u ht A piK Pu iso_u hiso_u PFu
    (cartSliceX := cartSliceKS)
  let Pα0 : SlicePullback (SSet.const t_S) (SSet.const K_S) (SSet.yonedaEquiv.symm e_α.edge) :=
    (nonempty_slicePullback πS.sourceTopos.connectivityAmbient.isCartesianFibration e_α).some
  let Pe_id : SlicePullback (SSet.const K_S) (SSet.const K_S)
      (SSet.yonedaEquiv.symm (Edge.id K_S).edge) :=
    (nonempty_slicePullback πS.sourceTopos.connectivityAmbient.isCartesianFibration (Edge.id K_S)).some
  have hsq : homMk e_α ≫ homMk (Edge.id K_S) = homMk e_t ≫ homMk e_Fu := by
    rw [HomotopyCategory.homMk_id, Category.comp_id, he_α]
  let θ_sq : SSet.mapHomotopyCategory Pe_id.functor ⋙ slicePullbackFibreFunctor Pα0 ≅
      slicePullbackFibreFunctor PFu :=
    BandedGerbeSliceDescent.slicePullbackFibreSquareNatIso πS.sourceTopos he_t_iso hsq Pα0 PFu Pe_id
  let θ_id : SSet.mapHomotopyCategory Pe_id.functor ≅
      𝟭 (simplicialOvercategory (SSet.const K_S : (Δ[0] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    BandedGerbeSliceDescent.idNatIso Pe_id
  let θ_comb : slicePullbackFibreFunctor Pα0 ≅ slicePullbackFibreFunctor PFu :=
    (Functor.isoWhiskerRight θ_id (slicePullbackFibreFunctor Pα0)).symm ≪≫ θ_sq
  let iso_const : (SSet.mapHomotopyCategory πS.inverseImage).obj (HomotopyCategory.mk A.val) ≅
      HomotopyCategory.mk A_S.val :=
    sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
      eqToIso (congrArg HomotopyCategory.mk hAS.symm)
  let iso_α0 : (slicePullbackFibreFunctor Pα0).obj (HomotopyCategory.mk piK_S0.t) ≅
      HomotopyCategory.mk A_S.val :=
    θ_comb.app (HomotopyCategory.mk piK_S0.t) ≪≫ iso_Fu ≪≫ iso_const
  have hiso_α0 :
      letI := piK_S0.cartSlice
      letI := piK_S0.grpObj
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα0) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos ht_S Pα0
      letI : (slicePullbackFibreFunctor Pα0).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα0).monObjObj (HomotopyCategory.mk piK_S0.t)
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      IsMonHom iso_α0.hom := by
    let : (simplicialOvercategory (SSet.const K_S : (Δ[0] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let := piK_S0.cartSlice
    let := piK_S0.grpObj
    let : PreservesFiniteProducts (slicePullbackFibreFunctor Pα0) :=
      preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos ht_S Pα0
    let : (slicePullbackFibreFunctor Pα0).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : PreservesFiniteProducts (slicePullbackFibreFunctor PFu) :=
      preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos ht_Fu PFu
    let : (slicePullbackFibreFunctor PFu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory πS.inverseImage) :=
      preservesFiniteProducts_inverseImage πS
    let : (SSet.mapHomotopyCategory πS.inverseImage).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : PreservesFiniteProducts (SSet.mapHomotopyCategory Pe_id.functor) :=
      BandedGerbeSliceDescent.preservesFiniteProducts_slicePullbackFunctor πS.sourceTopos Pe_id
    let : (SSet.mapHomotopyCategory Pe_id.functor).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let m0 := (slicePullbackFibreFunctor Pα0).monObjObj (HomotopyCategory.mk piK_S0.t)
    let m1 := (slicePullbackFibreFunctor PFu).monObjObj (HomotopyCategory.mk piK_S0.t)
    let m2 := ((SSet.mapHomotopyCategory πS.inverseImage).grpObjObj
      (G := HomotopyCategory.mk A.val)).toMonObj
    let m3 : MonObj (HomotopyCategory.mk A_S.val) :=
      (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂).toMonObj
    have h01 : @IsMonHom _ _ _ _ _ m0 m1 (θ_comb.hom.app (HomotopyCategory.mk piK_S0.t)) :=
      isMonHom_natTrans_app_of_monoidal θ_comb.hom (HomotopyCategory.mk piK_S0.t)
    have h12 : @IsMonHom _ _ _ _ _ m1 m2 iso_Fu.hom := hiso_Fu
    have h23 : @IsMonHom _ _ _ _ _ m2 m3 iso_const.hom := by
      have key : ∀ (v : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (hv : v = overcategoryVertex πS₁),
          @IsMonHom _ _ _ _ _ m2 (hv.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂).toMonObj
            ((sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂ ≪≫
              eqToIso (congrArg HomotopyCategory.mk hv.symm)).hom) := by
        rintro _ rfl
        simp only [eqToIso_refl, Iso.trans_refl]
        exact isMonHom_sliceInverseImageConstantIso πS adjS hqS hlimS hS₁ hS₂
      exact key A_S.val hAS
    have h03 := @instIsMonHomComp _ _ _ _ _ _ m0 m2 m3 _ _
      (@instIsMonHomComp _ _ _ _ _ _ m0 m1 m2 _ _ h01 h12) h23
    have hGrpEq := grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ A_S hAS
    have hEq : (θ_comb.hom.app (HomotopyCategory.mk piK_S0.t) ≫ iso_Fu.hom) ≫ iso_const.hom =
        iso_α0.hom := by
      simp only [iso_α0, Iso.trans_hom, Category.assoc]
      rfl
    have hCast : ∀ (g₁ g₂ : GrpObj (HomotopyCategory.mk A_S.val)) (hg : g₁ = g₂)
        (f₁ f₂ : (slicePullbackFibreFunctor Pα0).obj (HomotopyCategory.mk piK_S0.t) ⟶
          HomotopyCategory.mk A_S.val) (hf : f₁ = f₂),
        @IsMonHom _ _ _ _ _ m0 g₁.toMonObj f₁ → @IsMonHom _ _ _ _ _ m0 g₂.toMonObj f₂ := by
      rintro _ _ rfl _ _ rfl h; exact h
    exact hCast _ _ hGrpEq.symm _ _ hEq h03
  have hPack : ∀ (s₀ k₀ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
      (hs₀ : s₀ = t_S) (hk₀ : k₀ = K_S) (e₀ : Edge s₀ k₀) (he₀ : e₀.edge = e_α.edge)
      (ht₀ : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) s₀),
      ∃ (piK_S : SphereHomotopyGroupData πS.sourceTopos m k₀)
        (Pα : SlicePullback (SSet.const s₀) (SSet.const k₀) (SSet.yonedaEquiv.symm e₀.edge))
        (iso_α : (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
          HomotopyCategory.mk A_S.val),
        letI := piK_S.cartSlice
        letI := piK_S.grpObj
        letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
          preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos ht₀ Pα
        letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
        letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
        IsMonHom iso_α.hom := by
    rintro _ _ rfl rfl e₀ he₀ ht₀
    obtain rfl : e₀ = e_α := Edge.ext he₀
    exact ⟨piK_S0, Pα0, iso_α0, hiso_α0⟩
  obtain ⟨piK_S, Pα, iso_α, hiso_α⟩ :=
    hPack _ _ hα_src_eq hα_tgt_eq (edgeOfArrowShape α) hEdge_α ht_α
  exact ⟨α, ht_α, hu_α, piK_S, Pα, iso_α, hα_src, hα_tgt, hiso_α⟩

end SliceConstantGroupAndSectionBaseChange

end

end HigherToposTheory.BandedGerbeBaseChange
