module

public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
public import HigherToposTheory.Chapter7.HomotopyGroupGrpNatural

import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.FunctorFamilies
import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SliceTautologicalArrow
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.HomotopyGroupBasePoint
import HigherToposTheory.Chapter7.LeftAdjointableSquares
import HigherToposTheory.Chapter7.SlicePullbackFunctors
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
-- `import all` is required because `ConstantConeMappingSets.sliceObjectPoint` / `liftVertex` /
-- `restrict_liftVertex` and `BandedGerbeCompatibility.cotensorComparisonIso` /
-- `sphereHomotopyGroupTotalMap` / `canonicalSphereHomotopyGroupTotalMap` / `sphereCotensorOverEdge`
-- are non-`@[expose]` definitions in upstream modules.
import all HigherToposTheory.Chapter6.ConstantConeMappingSets
import all HigherToposTheory.Chapter6.SlicePullbackSquares
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter7.BandedGerbeCompatibility

/-!
# Adapter from HTT Proposition 7.2.2.12 to `BandedGerbeCompatibility.PureProp72212Input`

This module constructs `PureProp72212GrpInput` (`n = 1`) and `PureProp72212CommGrpInput`
(`n = m + 2 ≥ 2`) from the natural homotopy-group equivalences
`IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural` and
`IsInfinityTopos.exists_homotopyGroupFunctor_commGrp_natural` of
[HTT Proposition 7.2.2.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=746)
(April 9, 2017, printed p. 728), discharging the `fiberIso` / `fiberIso_isMonHom` /
`fiberIso_naturality` adapter obligations of
`HigherToposTheory.Chapter7.BandedGerbeCompatibility`.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
  Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge arrowVertexOfEdge_eq
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one boundaryLastVertex
    exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod MonObj

universe u

namespace HigherToposTheory.BandedGerbeEMAdapter

noncomputable section

/-! ## Section 1: Monoid compatibility of `cotensorComparisonIso` and `truncationComparisonIso` -/

section CotensorAndTruncationComparison

variable {C : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}

/-- `cotensorComparisonIso` intertwines `sphereEvaluationHom` for two limit cones on `const y`. -/
theorem sphereEvaluationHom_comp_cotensorComparisonIso {n : ℕ}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (d : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    (a : SimplicialHomotopyGroup (sliceObjectMaps d) n (sliceObjectPoint d)) :
    sphereEvaluationHom d hq₁ hlim₁ a ≫
        (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex n)).hom =
      sphereEvaluationHom d hq₂ hlim₂ a := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (∂Δ[n + 1] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
  let v₀ := coneSliceVertex (simplicialUndercategoryFiberHomEquiv _ _ _ g).1
    ((simplicialUndercategoryFiberHomEquiv _ _ _ g).2.2.trans (SSet.comp_const _ _))
  obtain ⟨e₁, he₁s, he₁t⟩ := (isFinal_coneSliceVertex hlim₁ hq₁).exists_hom v₀
  obtain ⟨e₂, he₂s, he₂t⟩ := (isFinal_coneSliceVertex hlim₂ hq₂).exists_hom v₀
  let e₁' : Edge v₀ (coneSliceVertex q₁ hq₁) := Edge.mk e₁ he₁s he₁t
  let e₂' : Edge v₀ (coneSliceVertex q₂ hq₂) := Edge.mk e₂ he₂s he₂t
  obtain ⟨em, hem⟩ := exists_edge_of_homotopyCategory_hom (limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  have hcomp : homMk e₁' ≫ homMk em = homMk e₂' := by
    have t₂ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hlim₂ hq₂)).isTerminal_homotopyCategory.some
    exact t₂.hom_ext _ _
  let r := constantSliceRestrict y (SSet.const (boundaryLastVertex n) :
    (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1])
  have hr₀ : r.app (op ⦋0⦌) v₀ = d := by
    dsimp only [v₀]
    rw [← liftVertex_eq_coneSliceVertex g]
    exact restrict_liftVertex hg
  have hr₁ : r.app (op ⦋0⦌) (coneSliceVertex q₁ hq₁) =
      cotensorEvaluation q₁ hq₁ (boundaryLastVertex n) :=
    constantSliceRestrict_coneSliceVertex _ hq₁
  have hr₂ : r.app (op ⦋0⦌) (coneSliceVertex q₂ hq₂) =
      cotensorEvaluation q₂ hq₂ (boundaryLastVertex n) :=
    constantSliceRestrict_coneSliceVertex _ hq₂
  have hf₁ : sphereEvaluationHom d hq₁ hlim₁ (SimplicialHomotopyGroup.sphereClass g hg) =
      homMk ((e₁'.map r).ofEq hr₀ hr₁) :=
    sphereEvaluationHom_sphereClass hq₁ hlim₁ hg e₁' ((e₁'.map r).ofEq hr₀ hr₁) rfl
  have hf₂ : sphereEvaluationHom d hq₂ hlim₂ (SimplicialHomotopyGroup.sphereClass g hg) =
      homMk ((e₂'.map r).ofEq hr₀ hr₂) :=
    sphereEvaluationHom_sphereClass hq₂ hlim₂ hg e₂' ((e₂'.map r).ofEq hr₀ hr₂) rfl
  rw [hf₁, hf₂]
  have hmap : homMk (e₁'.map r) ≫ homMk (em.map r) = homMk (e₂'.map r) := by
    change (SSet.mapHomotopyCategory r).map (homMk e₁') ≫
      (SSet.mapHomotopyCategory r).map (homMk em) =
      (SSet.mapHomotopyCategory r).map (homMk e₂')
    rw [← Functor.map_comp, hcomp]
    rfl
  dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom,
    homotopyCategoryMap]
  rw [← hem]
  have hOfEq {D : SSet.{u}} [D.Quasicategory] {a a' b b' : D _⦋0⦌}
      (ha : a = a') (hb : b = b') (e : Edge a b) :
      homMk (e.ofEq ha hb) =
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e ≫
          eqToHom (congrArg HomotopyCategory.mk hb) := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl
  rw [hOfEq hr₀ hr₁ (e₁'.map r), hOfEq hr₀ hr₂ (e₂'.map r)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  change eqToHom (congrArg HomotopyCategory.mk hr₀.symm) ≫
      homMk (e₁'.map r) ≫ homMk (em.map r) ≫ eqToHom (congrArg HomotopyCategory.mk hr₂) =
    eqToHom (congrArg HomotopyCategory.mk hr₀.symm) ≫
      homMk (e₂'.map r) ≫ eqToHom (congrArg HomotopyCategory.mk hr₂)
  rw [← Category.assoc (homMk (e₁'.map r)), hmap]
  rfl

/-- `cotensorComparisonIso` is a homomorphism of the `sphereEvaluationGrpObj` group structures. -/
theorem isMonHom_cotensorComparisonIso {n : ℕ}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂) :
    letI := sphereEvaluationGrpObj hq₁ hlim₁
    letI := sphereEvaluationGrpObj hq₂ hlim₂
    IsMonHom (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let _ := sphereEvaluationGrpObj hq₁ hlim₁
  let _ := sphereEvaluationGrpObj hq₂ hlim₂
  refine isMonHom_of_comp_mul _ fun {W} a b ↦ ?_
  induction W using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq₁ hlim₁).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq₁ hlim₁).2 b
  rw [← sphereEvaluationHom_mul, sphereEvaluationHom_comp_cotensorComparisonIso,
    sphereEvaluationHom_comp_cotensorComparisonIso, sphereEvaluationHom_comp_cotensorComparisonIso]
  exact sphereEvaluationHom_mul hq₂ hlim₂ a b

/-- Unique comparison isomorphism between two `0`-truncations of sphere cotensors in `h(X_{/y})`. -/
def truncationComparisonIso {X : SSet.{u + 1}} [X.Quasicategory] {y : X _⦋0⦌} {n : ℕ}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {t₁ t₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τ₁ : Edge (cotensorEvaluation q₁ hq₁ k) t₁)
    (τ₂ : Edge (cotensorEvaluation q₂ hq₂ k) t₂)
    (hτ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₁.edge))
    (hτ₂ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₂.edge)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    HomotopyCategory.mk t₁ ≅ HomotopyCategory.mk t₂ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have ⟨ht₁, hbij₁⟩ := (isLocalizationMorphism_zero_iff_bijective τ₁).1 hτ₁
  have ⟨ht₂, hbij₂⟩ := (isLocalizationMorphism_zero_iff_bijective τ₂).1 hτ₂
  let iso := cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ k
  let f : HomotopyCategory.mk t₁ ⟶ HomotopyCategory.mk t₂ :=
    (Equiv.ofBijective _ (hbij₁ t₂ ht₂)).symm (iso.hom ≫ homMk τ₂)
  let g : HomotopyCategory.mk t₂ ⟶ HomotopyCategory.mk t₁ :=
    (Equiv.ofBijective _ (hbij₂ t₁ ht₁)).symm (iso.inv ≫ homMk τ₁)
  have hf : homMk τ₁ ≫ f = iso.hom ≫ homMk τ₂ :=
    (Equiv.ofBijective _ (hbij₁ t₂ ht₂)).apply_symm_apply _
  have hg : homMk τ₂ ≫ g = iso.inv ≫ homMk τ₁ :=
    (Equiv.ofBijective _ (hbij₂ t₁ ht₁)).apply_symm_apply _
  refine ⟨f, g, (hbij₁ t₁ ht₁).1 ?_, (hbij₂ t₂ ht₂).1 ?_⟩
  · change homMk τ₁ ≫ f ≫ g = homMk τ₁ ≫ 𝟙 _
    rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc, iso.hom_inv_id,
      Category.id_comp, Category.comp_id]
  · change homMk τ₂ ≫ g ≫ f = homMk τ₂ ≫ 𝟙 _
    rw [← Category.assoc, hg, Category.assoc, hf, ← Category.assoc, iso.inv_hom_id,
      Category.id_comp, Category.comp_id]

theorem homMk_comp_truncationComparisonIso {X : SSet.{u + 1}} [X.Quasicategory] {y : X _⦋0⦌} {n : ℕ}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    {t₁ t₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τ₁ : Edge (cotensorEvaluation q₁ hq₁ k) t₁)
    (τ₂ : Edge (cotensorEvaluation q₂ hq₂ k) t₂)
    (hτ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₁.edge))
    (hτ₂ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₂.edge)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk τ₁ ≫ (truncationComparisonIso hq₁ hlim₁ hq₂ hlim₂ k τ₁ τ₂ hτ₁ hτ₂).hom =
      (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ k).hom ≫ homMk τ₂ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (Equiv.ofBijective _
    (((isLocalizationMorphism_zero_iff_bijective τ₁).1 hτ₁).2 t₂
      ((isLocalizationMorphism_zero_iff_bijective τ₂).1 hτ₂).1)).apply_symm_apply _

/-- `truncationComparisonIso` is a group isomorphism between two `0`-truncations of sphere
cotensors in `h(X_{/y})`. -/
theorem isMonHom_truncationComparisonIso {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {y : X _⦋0⦌} {n : ℕ}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1 + 1] : SSet.{u + 1}) ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    {t₁ t₂ : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (τ₁ : Edge (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (n + 1))) t₁)
    (τ₂ : Edge (cotensorEvaluation q₂ hq₂ (boundaryLastVertex (n + 1))) t₂)
    (hτ₁ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₁.edge))
    (hτ₂ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ₂.edge))
    [GrpObj (HomotopyCategory.mk t₁)] [GrpObj (HomotopyCategory.mk t₂)]
    (hG₁ : letI := sphereEvaluationGrpObj hq₁ hlim₁; IsMonHom (homMk τ₁))
    (hG₂ : letI := sphereEvaluationGrpObj hq₂ hlim₂; IsMonHom (homMk τ₂)) :
    letI : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    IsMonHom (truncationComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))
      τ₁ τ₂ hτ₁ hτ₂).hom := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let hS := isInfinityTopos_simplicialOvercategory hX y
  let _ := sphereEvaluationGrpObj hq₁ hlim₁
  let _ := sphereEvaluationGrpObj hq₂ hlim₂
  have hIso : IsMonHom (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom :=
    isMonHom_cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂
  let ψ := (truncationComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))
    τ₁ τ₂ hτ₁ hτ₂).hom
  have hψ : homMk τ₁ ≫ ψ =
      (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom ≫ homMk τ₂ :=
    homMk_comp_truncationComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1)) τ₁ τ₂ hτ₁ hτ₂
  have ht₂ : IsTruncatedObject 0 t₂ := ((isLocalizationMorphism_zero_iff_bijective τ₂).1 hτ₂).1
  refine ⟨?_, ?_⟩
  · calc
      η[HomotopyCategory.mk t₁] ≫ ψ
        = (η[HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (n + 1)))] ≫
            homMk τ₁) ≫ ψ := by rw [hG₁.one_hom]
      _ = η[HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (n + 1)))] ≫
            (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom ≫
            homMk τ₂ := by rw [Category.assoc, hψ]
      _ = η[HomotopyCategory.mk (cotensorEvaluation q₂ hq₂ (boundaryLastVertex (n + 1)))] ≫
            homMk τ₂ := by rw [← Category.assoc, hIso.one_hom]
      _ = η[HomotopyCategory.mk t₂] := hG₂.one_hom
  · apply (hS.bijective_tensorHom_zeroTruncation_comp hτ₁ ht₂).1
    dsimp only
    calc
      (homMk τ₁ ⊗ₘ homMk τ₁) ≫ μ[HomotopyCategory.mk t₁] ≫ ψ
        = ((homMk τ₁ ⊗ₘ homMk τ₁) ≫ μ[HomotopyCategory.mk t₁]) ≫ ψ := by rw [Category.assoc]
      _ = (μ[HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (n + 1)))] ≫
            homMk τ₁) ≫ ψ := by rw [hG₁.mul_hom]
      _ = μ[HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ (boundaryLastVertex (n + 1)))] ≫
            (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom ≫
            homMk τ₂ := by rw [Category.assoc, hψ]
      _ = ((cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom ⊗ₘ
            (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom) ≫
            μ[HomotopyCategory.mk (cotensorEvaluation q₂ hq₂ (boundaryLastVertex (n + 1)))] ≫
            homMk τ₂ := by rw [← Category.assoc, hIso.mul_hom, Category.assoc]
      _ = ((cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom ⊗ₘ
            (cotensorComparisonIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom) ≫
            (homMk τ₂ ⊗ₘ homMk τ₂) ≫ μ[HomotopyCategory.mk t₂] := by rw [hG₂.mul_hom]
      _ = ((homMk τ₁ ≫ ψ) ⊗ₘ (homMk τ₁ ≫ ψ)) ≫ μ[HomotopyCategory.mk t₂] := by
            rw [← Category.assoc, tensorHom_comp_tensorHom, ← hψ]
      _ = (homMk τ₁ ⊗ₘ homMk τ₁) ≫ (ψ ⊗ₘ ψ) ≫ μ[HomotopyCategory.mk t₂] := by
            rw [← tensorHom_comp_tensorHom, Category.assoc]

end CotensorAndTruncationComparison

/-! ## Section 2: Pullback-evaluation comparison compatible with total maps -/

section PullbackEvaluationComparison

variable {C Z : SSet.{u}} [C.Quasicategory]

private theorem lift_const_swapCylinder_local {X S T W : SSet.{u}} (H : X ⊗ S ⟶ (ihom T).obj W)
    (t : T _⦋0⦌) : lift (SSet.const t) (𝟙 S) ≫ SliceClassification.swapCylinder H =
      curry (H ≫ evalAtVertex t W) := by
  rw [SliceClassification.swapCylinder, ← curry_natural_left, comp_evalAtVertex, ← Category.assoc]
  refine congrArg (fun k ↦ curry (k ≫ uncurry H)) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.comp_const]
  · apply CartesianMonoidalCategory.hom_ext <;> simp

private theorem curry_swapCylinder_eval_zero {X W : SSet.{u}}
    (H : X ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj W) :
    curry (SliceClassification.swapCylinder H) ≫ arrowEndpoint ((ihom X).obj W) 0 =
      curry (H ≫ arrowEndpoint W 0) := by
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact lift_const_swapCylinder_local H (stdSimplex.obj₀Equiv.symm 0)

private theorem curry_swapCylinder_eval_one {X W : SSet.{u}}
    (H : X ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj W) :
    curry (SliceClassification.swapCylinder H) ≫ arrowEndpoint ((ihom X).obj W) 1 =
      curry (H ≫ arrowEndpoint W 1) := by
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  exact lift_const_swapCylinder_local H (stdSimplex.obj₀Equiv.symm 1)

private theorem δ_zero_curry_swapCylinder_eq {X W : SSet.{u}}
    {H₁ H₂ : X ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj W}
    (h : SSet.ι₁ ≫ H₁ = SSet.ι₁ ≫ H₂) :
    stdSimplex.δ 0 ≫ curry (SliceClassification.swapCylinder H₁) =
      stdSimplex.δ 0 ≫ curry (SliceClassification.swapCylinder H₂) := by
  have key (H : X ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj W) :
      stdSimplex.δ 0 ≫ curry (SliceClassification.swapCylinder H) =
        curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫
          SliceClassification.swapFamily (SSet.ι₁ ≫ H)) := by
    rw [stdSimplex.δ_zero_eq_const, ← curry_natural_left]
    change curry _ = curry (fst (Δ[1] : SSet.{u}) Δ[0] ≫
      SliceClassification.swapFamily (lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ H))
    rw [← SliceClassification.const_swapCylinder H]
    congr 1
  rw [key H₁, key H₂, h]

private theorem curry_comp_evalAtVertex {X W : SSet.{u}}
    (G : X ⊗ Δ[1] ⟶ W) (k : X _⦋0⦌) :
    curry G ≫ evalAtVertex k W = IntervalCorrespondence.intervalEdge k ≫ G := by
  rw [comp_evalAtVertex, uncurry_curry]

private theorem evalAtVertex_curry_vertex {X W : SSet.{u}}
    (m : X ⟶ W) (i : Fin 2) (G : X ⊗ Δ[1] ⟶ W)
    (hG : (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ G = m) :
    (if i = 0 then stdSimplex.δ 1 else stdSimplex.δ 0) ≫ curry G =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X W m) := by
  have hconst : (if i = 0 then stdSimplex.δ 1 else stdSimplex.δ 0) =
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  rw [hconst, ← curry_natural_left]
  apply uncurry_injective
  rw [uncurry_curry]
  have h1 : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv X W m)) =
      fst X Δ[0] ≫ m := by
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint m (Δ[0] : SSet.{u})
  rw [h1]
  fin_cases i
  · dsimp only [↓reduceIte] at hG
    rw [← hG, ← Category.assoc]
    congr 1
  · dsimp only [Fin.reduceEq, ↓reduceIte] at hG
    rw [← hG, ← Category.assoc]
    congr 1

/-- Helper: an isomorphism edge in `Fun(K, C)` between `functionSpaceVertexEquiv K C m₁` and
`functionSpaceVertexEquiv K C m₂` induces a natural isomorphism
`mapHomotopyCategory m₁ ≅ mapHomotopyCategory m₂`. -/
private theorem exists_natIsoOfIsoEdge {K C : SSet.{u}} [K.Quasicategory] [C.Quasicategory]
    {m₁ m₂ : K ⟶ C}
    (ε : Edge (functionSpaceVertexEquiv K C m₁) (functionSpaceVertexEquiv K C m₂))
    (hε : IsIso (homMk ε)) :
    ∃ θ : mapHomotopyCategory m₁ ≅ mapHomotopyCategory m₂,
      ∀ k : K _⦋0⦌, θ.hom.app (HomotopyCategory.mk k) =
        eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₁ k).symm) ≫
          homMk (ε.map (evalAtVertex k C)) ≫
          eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₂ k)) := by
  have hε_pt (k : K _⦋0⦌) : IsIso (homMk (ε.map (evalAtVertex k C))) :=
    Functor.map_isIso (SSet.mapHomotopyCategory (evalAtVertex k C)) (homMk ε)
  have hz₁ (k : K _⦋0⦌) : (mapHomotopyCategory m₁).obj (HomotopyCategory.mk k) =
      HomotopyCategory.mk ((evalAtVertex k C).app (op ⦋0⦌) (functionSpaceVertexEquiv K C m₁)) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₁ k).symm
  have hz₂ (k : K _⦋0⦌) : (mapHomotopyCategory m₂).obj (HomotopyCategory.mk k) =
      HomotopyCategory.mk ((evalAtVertex k C).app (op ⦋0⦌) (functionSpaceVertexEquiv K C m₂)) :=
    congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₂ k).symm
  refine ⟨NatIso.ofComponents
    (fun k ↦ eqToIso (hz₁ (HomotopyCategory.objEquiv k)) ≪≫
      @asIso _ _ _ _ _ (hε_pt (HomotopyCategory.objEquiv k)) ≪≫
      eqToIso (hz₂ (HomotopyCategory.objEquiv k)).symm)
    (fun {a b} f ↦ by
      induction a using HomotopyCategory.rec with | mk a => ?_
      induction b using HomotopyCategory.rec with | mk b => ?_
      obtain ⟨f, rfl⟩ := SliceClassification.exists_homMk_eq f
      obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := C) f
      have hσ₁ := hσ m₁ (functionSpaceVertexEquiv K C m₁) rfl
      have hσ₂ := hσ m₂ (functionSpaceVertexEquiv K C m₂) rfl
      have hnat : homMk (ε.map (evalAtVertex a C)) ≫
            σ.app (HomotopyCategory.mk (functionSpaceVertexEquiv K C m₂)) =
          σ.app (HomotopyCategory.mk (functionSpaceVertexEquiv K C m₁)) ≫
            homMk (ε.map (evalAtVertex b C)) :=
        σ.naturality (homMk ε)
      rw [hσ₁, hσ₂] at hnat
      have hConj {x₁ y₁ a₁ b₁ x₂ y₂ a₂ b₂ : C.HomotopyCategory}
          (hx₁ : x₁ = a₁) (hy₁ : y₁ = b₁) (hx₂ : x₂ = a₂) (hy₂ : y₂ = b₂)
          {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {g₁ : a₁ ⟶ a₂} {g₂ : b₁ ⟶ b₂}
          (h : g₁ ≫ eqToHom hx₂.symm ≫ f₂ ≫ eqToHom hy₂ =
            (eqToHom hx₁.symm ≫ f₁ ≫ eqToHom hy₁) ≫ g₂) :
          f₁ ≫ eqToHom hy₁ ≫ g₂ ≫ eqToHom hy₂.symm =
            (eqToHom hx₁ ≫ g₁ ≫ eqToHom hx₂.symm) ≫ f₂ := by
        subst hx₁ hy₁ hx₂ hy₂
        simpa using h.symm
      exact hConj (hz₁ a) (hz₁ b) (hz₂ a) (hz₂ b) hnat), fun _ ↦ rfl⟩

/-- Helper: constructs the `2`-simplex `τ₀ : Δ[2] ⟶ Fun(K, C)` and isomorphism edge
`ε : (P.functor ≫ proj) ≫ F ⟶ pointSliceMap F g ≫ P'.functor ≫ proj` intertwining `P.projection ≫ F`
and `(pointSliceMap F g ▷ Δ[1]) ≫ P'.projection`. -/
private theorem exists_triangle_pointSliceMap (hC : AdmitsFiniteColimits C.op)
    {s g : ((ihom Z).obj C) _⦋0⦌} {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge)) (z : Z _⦋0⦌)
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    (he : (e.map (evalAtVertex z C)).edge = e'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge)) :
    let F := evalAtVertex z C
    let K := simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)
    let m₁ : K ⟶ C := (P.functor ≫ simplicialOvercategoryProjection _) ≫ F
    let m₂ : K ⟶ C := pointSliceMap F g ≫ P'.functor ≫ simplicialOvercategoryProjection _
    letI : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
    ∃ (τ₀ : (Δ[2] : SSet.{u}) ⟶ (ihom K).obj C)
      (ε : Edge (functionSpaceVertexEquiv K C m₁) (functionSpaceVertexEquiv K C m₂)),
      IsIso (homMk ε) ∧
      ε.edge = SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ₀) ∧
      stdSimplex.δ 0 ≫ τ₀ = curry ((pointSliceMap F g ▷ _) ≫ P'.projection) ∧
      stdSimplex.δ 1 ≫ τ₀ = curry (P.projection ≫ F) := by
  let F := evalAtVertex z C
  let K := simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)
  let E := (ihom K).obj C
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : K.Quasicategory := quasicategory_simplicialOvercategory _
  have : E.Quasicategory := functorSimplicialSet_quasicategory K C
  have : ((ihom (Δ[1] : SSet.{u})).obj E).Quasicategory := functorSimplicialSet_quasicategory _ E
  have : InnerFibration (arrowEndpoint E 1) := arrowTarget_innerFibration
  have hCart : IsCartesianFibration (arrowEndpoint C 1) :=
    isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun d ↦
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC) _ d
  have hF (S : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom Z).obj C) (hS : IsPullbackSquare S) :
      IsPullbackSquare (S ≫ F) :=
    SliceClassification.isPullbackSquare_evaluation hCart hS z
  let α : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := P.square ≫ (ihom _).map F
  let β : K ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u})).obj C := (pointSliceMap F g ▷ _) ≫ P'.square
  have h₁ : SSet.ι₁ ≫ α = SSet.ι₁ ≫ β := by
    rw [← Category.assoc, P.square_one, ← SliceClassification.pointSliceMap_overcategoryArrow,
      ← P'.square_one]
    rfl
  have hα : IsPullbackSquare (SliceClassification.swapCylinder α) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [SliceClassification.swapCylinder_comp_evaluation]
    have h := hF _ (P.isPullbackSquare_objectSquare k)
    rw [SlicePullback.objectSquare, ← uncurry_natural_right, Category.assoc] at h
    exact h
  have hβ : IsPullbackSquare (SliceClassification.swapCylinder β) := by
    refine SliceClassification.isPullbackSquare_functor_of_pointwise fun k ↦ ?_
    rw [SliceClassification.swapCylinder_comp_evaluation]
    have h := P'.isPullbackSquare_objectSquare ((pointSliceMap F g).app (op ⦋0⦌) k)
    have e_eq : lift (SSet.const k) (𝟙 _) ≫ β = IntervalCorrespondence.intervalEdge
        ((pointSliceMap F g).app (op ⦋0⦌) k) ≫ P'.square := by
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rw [e_eq]
    exact h
  let cα : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    curry (SliceClassification.swapCylinder α)
  let cβ : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj E :=
    curry (SliceClassification.swapCylinder β)
  have hCα : IsCartesianEdge (arrowEndpoint E 1) cα := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hα
  have hCβ : IsCartesianEdge (arrowEndpoint E 1) cβ := by
    rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare, uncurry_curry]
    exact hβ
  have hTarget : stdSimplex.δ 0 ≫ cα = stdSimplex.δ 0 ≫ cβ :=
    δ_zero_curry_swapCylinder_eq h₁
  have hBase : cβ ≫ arrowEndpoint E 1 = cα ≫ arrowEndpoint E 1 := by
    rw [curry_swapCylinder_eval_one, curry_swapCylinder_eval_one]
    refine congrArg curry ?_
    change ((pointSliceMap F g ▷ _) ≫ P'.square) ≫ arrowEndpoint C 1 =
      (P.square ≫ (ihom _).map F) ≫ arrowEndpoint C 1
    have h : (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint C 1 = arrowEndpoint _ 1 ≫ F :=
      ihom_map_comp_evalAtVertex _ F
    rw [Category.assoc, Category.assoc, h, ← Category.assoc P.square, P.square_target,
      P'.square_target, whiskerRight_snd_assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, ← he]
    rfl
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint E 1) hCβ
    (e := cα) hTarget.symm hBase
  have hD_cart : IsCartesianEdge (arrowEndpoint E 1) (stdSimplex.δ 2 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint E 1) τ
      (by rw [hτ₀]; exact hCβ)).2 (by rw [hτ₁]; exact hCα)
  let D_edge : Edge (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ τ))
      (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ stdSimplex.δ 2 ≫ τ)) :=
    Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ))
      (by rw [← stdSimplex.yonedaEquiv_δ_comp]) (by rw [← stdSimplex.yonedaEquiv_δ_comp])
  have hD_iso : IsIso (homMk D_edge) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint E 1) D_edge).2 ⟨?_, ?_⟩
    · rwa [show SSet.yonedaEquiv.symm D_edge.edge = stdSimplex.δ 2 ≫ τ from
        Equiv.symm_apply_apply _ _]
    · refine isIso_homMk_of_edge_eq _ _ ?_ (isEquivalenceEdge_comp_const (stdSimplex.σ 0)
        (stdSimplex.δ 1 ≫ cα ≫ arrowEndpoint E 1))
      refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ 2 ≫ τ) (arrowEndpoint E 1))
      rw [Edge.mk'_edge, Category.assoc, hτ, ← Category.assoc (stdSimplex.δ 2),
        stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  let τ₀ : (Δ[2] : SSet.{u}) ⟶ E := τ ≫ arrowEndpoint E 0
  have hα₀ : α ≫ arrowEndpoint C 0 = P.projection ≫ F := by
    have h : (ihom (Δ[1] : SSet.{u})).map F ≫ arrowEndpoint C 0 = arrowEndpoint _ 0 ≫ F :=
      ihom_map_comp_evalAtVertex _ F
    dsimp only [α, SlicePullback.projection]
    rw [Category.assoc, h, ← Category.assoc]
  have hβ₀ : β ≫ arrowEndpoint C 0 = (pointSliceMap F g ▷ _) ≫ P'.projection := by
    dsimp only [β, SlicePullback.projection]
    rw [Category.assoc]
  have hτ₀_1 : stdSimplex.δ 1 ≫ τ₀ = curry (P.projection ≫ F) := by
    dsimp only [τ₀]
    rw [← Category.assoc, hτ₁, curry_swapCylinder_eval_zero, hα₀]
  have hτ₀_0 : stdSimplex.δ 0 ≫ τ₀ = curry ((pointSliceMap F g ▷ _) ≫ P'.projection) := by
    dsimp only [τ₀]
    rw [← Category.assoc, hτ₀, curry_swapCylinder_eval_zero, hβ₀]
  let m₁ : K ⟶ C := (P.functor ≫ simplicialOvercategoryProjection _) ≫ F
  let m₂ : K ⟶ C := pointSliceMap F g ≫ P'.functor ≫ simplicialOvercategoryProjection _
  have hm₁_eq : SSet.ι₀ ≫ (P.projection ≫ F) = m₁ := by
    rw [← Category.assoc, P.ι₀_projection]
  have hm₂_eq : SSet.ι₀ ≫ ((pointSliceMap F g ▷ _) ≫ P'.projection) = m₂ := by
    have hι : SSet.ι₀ ≫ (pointSliceMap F g ▷ (Δ[1] : SSet.{u})) =
        pointSliceMap F g ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [← Category.assoc, hι, Category.assoc, P'.ι₀_projection]
  let v₁ : E _⦋0⦌ := functionSpaceVertexEquiv K C m₁
  let v₂ : E _⦋0⦌ := functionSpaceVertexEquiv K C m₂
  have hε_src : stdSimplex.δ 1 ≫ (stdSimplex.δ 2 ≫ τ₀) = SSet.yonedaEquiv.symm v₁ := by
    rw [← Category.assoc, stdSimplex_δ_one_δ_two, Category.assoc, hτ₀_1]
    exact evalAtVertex_curry_vertex m₁ 0 (P.projection ≫ F) hm₁_eq
  have hε_tgt : stdSimplex.δ 0 ≫ (stdSimplex.δ 2 ≫ τ₀) = SSet.yonedaEquiv.symm v₂ := by
    rw [← Category.assoc, stdSimplex_δ_zero_δ_two, Category.assoc, hτ₀_0]
    exact evalAtVertex_curry_vertex m₂ 0 ((pointSliceMap F g ▷ _) ≫ P'.projection) hm₂_eq
  let ε : Edge v₁ v₂ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ₀))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hε_src, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, hε_tgt, Equiv.apply_symm_apply])
  have hε_iso : IsIso (homMk ε) := by
    have hD0 : IsIso (homMk (D_edge.map (arrowEndpoint E 0))) :=
      Functor.map_isIso (SSet.mapHomotopyCategory (arrowEndpoint E 0)) (homMk D_edge)
    have hedge : (D_edge.map (arrowEndpoint E 0)).edge = ε.edge := by
      change (arrowEndpoint E 0).app (op ⦋1⦌) (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ)) =
        SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ ≫ arrowEndpoint E 0)
      rw [← SSet.yonedaEquiv_comp, Category.assoc]
    have hIsoEq {a a' b b' : E _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge)
        (h : IsIso (homMk e₁)) : IsIso (homMk e₂) := by
      have ha : a = a' := e₁.src_eq.symm.trans ((congrArg (E.δ 1) he).trans e₂.src_eq)
      have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg (E.δ 0) he).trans e₂.tgt_eq)
      subst ha hb
      rwa [Edge.ext he] at h
    exact hIsoEq hedge hD0
  exact ⟨τ₀, ε, hε_iso, rfl, hτ₀_0, hτ₀_1⟩

private theorem compIso_trans_hom_app {A B D C : SSet.{u}} (f₁ : A ⟶ B) (f₂ : B ⟶ C)
    (g₁ : A ⟶ D) (g₂ : D ⟶ C)
    (θ₀ : mapHomotopyCategory (f₁ ≫ f₂) ≅ mapHomotopyCategory (g₁ ≫ g₂)) (a : A _⦋0⦌) :
    ((IntervalCorrespondence.mapHomotopyCategoryCompIso f₁ f₂).symm ≪≫ θ₀ ≪≫
        IntervalCorrespondence.mapHomotopyCategoryCompIso g₁ g₂).hom.app (HomotopyCategory.mk a) =
      θ₀.hom.app (HomotopyCategory.mk a) :=
  (Category.id_comp _).trans (Category.comp_id _)

/-- **Pullback-evaluation comparison compatible with pullback projections.**
Strengthens `SlicePullback.nonempty_fibreFunctorAt_iso` by producing a natural isomorphism
`θ : P.fibreFunctorAt z ≅ mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor`
whose component at every object `a` of `Fun(Z, C)_{/g}` intertwines `P'.edge (sliceValueAt z a)`
with `(P.edge a).map (evalAtVertex z C)`. -/
theorem exists_fibreFunctorAt_iso_edge (hC : AdmitsFiniteColimits C.op)
    {s g : ((ihom Z).obj C) _⦋0⦌} {e : Edge s g}
    (P : SlicePullback (SSet.const s) (SSet.const g) (SSet.yonedaEquiv.symm e.edge)) (z : Z _⦋0⦌)
    {s' : C _⦋0⦌} {e' : Edge s' ((evalAtVertex z C).app (op ⦋0⦌) g)}
    (he : (e.map (evalAtVertex z C)).edge = e'.edge)
    (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge)) :
    ∃ θ : P.fibreFunctorAt z ≅
        mapHomotopyCategory (pointSliceMap (evalAtVertex z C) g) ⋙ P'.fibreFunctor,
      ∀ a : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)) _⦋0⦌,
        θ.hom.app (HomotopyCategory.mk a) ≫ homMk (P'.edge (sliceValueAt z a)) =
          homMk ((P.edge a).map (evalAtVertex z C)) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (ConcreteCategory.congr_hom
                (congr_app (pointSliceMap_projection (evalAtVertex z C) g) (op ⦋0⦌)) a).symm) := by
  let F := evalAtVertex z C
  let K := simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u}) ⟶ (ihom Z).obj C)
  have : ((ihom Z).obj C).Quasicategory := functorSimplicialSet_quasicategory Z C
  have : K.Quasicategory := quasicategory_simplicialOvercategory _
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  obtain ⟨τ₀, ε, hε_iso, hε_edge, hτ₀_0, hτ₀_1⟩ := exists_triangle_pointSliceMap hC P z he P'
  let m₁ : K ⟶ C := (P.functor ≫ simplicialOvercategoryProjection _) ≫ F
  let m₂ : K ⟶ C := pointSliceMap F g ≫ P'.functor ≫ simplicialOvercategoryProjection _
  obtain ⟨θ₀, hθ₀⟩ := exists_natIsoOfIsoEdge ε hε_iso
  let θ : P.fibreFunctorAt z ≅ mapHomotopyCategory (pointSliceMap F g) ⋙ P'.fibreFunctor :=
    (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _).symm ≪≫ θ₀ ≪≫
      IntervalCorrespondence.mapHomotopyCategoryCompIso _ _
  refine ⟨θ, fun a ↦ ?_⟩
  let s_a : C _⦋2⦌ := SSet.yonedaEquiv (τ₀ ≫ evalAtVertex a C)
  have hs₂ : (ε.map (evalAtVertex a C)).edge = C.δ 2 s_a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    change (evalAtVertex a C).app (op ⦋1⦌) ε.edge =
      SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ₀ ≫ evalAtVertex a C)
    rw [hε_edge, ← SSet.yonedaEquiv_comp, Category.assoc]
  have hs₀ : (P'.edge (sliceValueAt z a)).edge = C.δ 0 s_a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀_0, curry_comp_evalAtVertex,
      ← Category.assoc]
    have hpt : IntervalCorrespondence.intervalEdge a ≫ (pointSliceMap F g ▷ _) =
        IntervalCorrespondence.intervalEdge (sliceValueAt z a) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, IntervalCorrespondence.intervalEdge, lift_fst_assoc,
          lift_fst, SSet.const_comp]
      · rw [Category.assoc, whiskerRight_snd, IntervalCorrespondence.intervalEdge, lift_snd,
          lift_snd]
    rw [hpt, ← P'.yonedaEquiv_symm_edge, Equiv.apply_symm_apply]
  have hs₁ : ((P.edge a).map F).edge = C.δ 1 s_a := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀_1, curry_comp_evalAtVertex,
      ← Category.assoc, ← P.yonedaEquiv_symm_edge, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have hTri := homMk_triangle_of_simplex s_a (ε.map (evalAtVertex a C))
    (P'.edge (sliceValueAt z a)) ((P.edge a).map F) hs₂ hs₀ hs₁
    (evalAtVertex_app_functionSpaceVertexEquiv m₂ a)
    (evalAtVertex_app_functionSpaceVertexEquiv m₁ a)
    (ConcreteCategory.congr_hom
      (congr_app (pointSliceMap_projection F g) (op ⦋0⦌)) a).symm
  have hθ_app : θ.hom.app (HomotopyCategory.mk a) =
      eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₁ a).symm) ≫
        homMk (ε.map (evalAtVertex a C)) ≫
        eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₂ a)) :=
    (compIso_trans_hom_app _ _ _ _ θ₀ a).trans (hθ₀ a)
  have h1 : θ.hom.app (HomotopyCategory.mk a) ≫ homMk (P'.edge (sliceValueAt z a)) =
      eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₁ a).symm) ≫
        homMk (ε.map (evalAtVertex a C)) ≫
        eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₂ a)) ≫
        homMk (P'.edge (sliceValueAt z a)) :=
    (congrArg (· ≫ homMk (P'.edge (sliceValueAt z a))) hθ_app).trans
      ((Category.assoc _ _ _).trans (congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)))
  have h2 : eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₁ a).symm) ≫
        (homMk (ε.map (evalAtVertex a C)) ≫
          eqToHom (congrArg HomotopyCategory.mk (evalAtVertex_app_functionSpaceVertexEquiv m₂ a)) ≫
          homMk (P'.edge (sliceValueAt z a))) =
      homMk ((P.edge a).map F) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom
            (congr_app (pointSliceMap_projection F g) (op ⦋0⦌)) a).symm) := by
    rw [hTri, ← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  exact h1.trans h2

end PullbackEvaluationComparison

/-! ## Section 3: Family naturality and homotopy invariance of `canonicalSphereHomotopyGroupTotalMap` -/

section FamilySphereHomotopyGroupNaturality

variable {X : SSet.{u + 1}} [X.Quasicategory]

private abbrev arrowSlice {y z : X _⦋0⦌} (e : Edge y z) : SSet.{u + 1} :=
  simplicialOvercategory (SSet.const (arrowVertexOfEdge e) :
    (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)

private def swapArrow {y z : X _⦋0⦌} (e : Edge y z) :
    arrowSlice e ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry (lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ snd (arrowSlice e) Δ[1])
      (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]))
        (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ fst (arrowSlice e) Δ[1])) ≫
    uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e) :
      (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X))))

omit [X.Quasicategory] in
private theorem swapArrow_target {y z : X _⦋0⦌} (e : Edge y z) :
    swapArrow e ≫ arrowEndpoint X 1 = snd (arrowSlice e) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge := by
  rw [swapArrow, LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := arrowSlice e ⊗ Δ[1]) 1 ≫
      lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ snd (arrowSlice e) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ fst (arrowSlice e) Δ[1])) =
      lift (snd (arrowSlice e) Δ[1])
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (arrowSlice e) Δ[1])) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  rw [← Category.assoc, h1]
  have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (arrowSlice e) Δ[1]) ≫
      uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) =
      SSet.const (arrowVertexOfEdge e) := by
    have hfac : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (arrowSlice e) Δ[1]) =
        fst (arrowSlice e) Δ[1] ≫
          LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := arrowSlice e) 1 := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    rw [hfac, Category.assoc]
    change fst (arrowSlice e) Δ[1] ≫
      overcategoryArrow (SSet.const (arrowVertexOfEdge e)) ≫ arrowEndpoint _ 1 = _
    rw [overcategoryArrow, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const,
      SSet.comp_const]
  have h3 : lift (snd (arrowSlice e) Δ[1])
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (fst (arrowSlice e) Δ[1])) ≫
      uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e) :
        (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X))) =
      lift (snd (arrowSlice e) Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
        uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge e)) := by
    have hfac : lift (snd (arrowSlice e) Δ[1])
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (fst (arrowSlice e) Δ[1])) =
        lift (snd (arrowSlice e) Δ[1]) (𝟙 (arrowSlice e ⊗ Δ[1])) ≫
          ((Δ[1] : SSet.{u + 1}) ◁
            lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (fst (arrowSlice e) Δ[1])) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hfac, Category.assoc, ← uncurry_natural_left, h2]
    have hconst : (SSet.const (arrowVertexOfEdge e) :
        arrowSlice e ⊗ Δ[1] ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) =
        stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm (arrowVertexOfEdge e) := by
      rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hconst, uncurry_natural_left, ← Category.assoc]
    congr 1
  rw [h3]
  have hun : uncurry (SSet.yonedaEquiv.symm (arrowVertexOfEdge e)) =
      fst (Δ[1] : SSet.{u + 1}) Δ[0] ≫ SSet.yonedaEquiv.symm e.edge := by
    rw [← functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
    have h0 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [h0, Category.id_comp] using
      LeanFormalizations.Quasicategories.uncurry_functionSpaceDiagramPoint
        (SSet.yonedaEquiv.symm e.edge) (Δ[0] : SSet.{u + 1})
  rw [hun, lift_fst_assoc]

/-- Natural map `K ⊗ Δ[1] ⟶ ArrowsOver e` sending an object `a : a_0 ⟶ a_1` over `e` in
`Fun(Δ[1], X)_{/e}` to its square in `ArrowsOver e`. -/
private def arrowSliceNatural {y z : X _⦋0⦌} (e : Edge y z) :
    arrowSlice e ⊗ (Δ[1] : SSet.{u + 1}) ⟶ ArrowsOver e :=
  pullback.lift (swapArrow e) (snd (arrowSlice e) Δ[1]) (swapArrow_target e)

private def arrowSliceZero {y z : X _⦋0⦌} (e : Edge y z) :
    arrowSlice e ⟶ simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  pointSliceMap (arrowEndpoint X 0) (arrowVertexOfEdge e) ≫
    (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (arrowVertexOfEdge_endpoint_zero e))).hom

private def arrowSliceOne {y z : X _⦋0⦌} (e : Edge y z) :
    arrowSlice e ⟶ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
  pointSliceMap (arrowEndpoint X 1) (arrowVertexOfEdge e) ≫
    (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (arrowVertexOfEdge_endpoint_one e))).hom

omit [X.Quasicategory] in
private theorem ι₀_arrowSliceNatural {y z : X _⦋0⦌} (e : Edge y z) :
    SSet.ι₀ ≫ arrowSliceNatural e = arrowSliceZero e ≫ ArrowsOver.ofSource e := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_fst, Category.assoc,
      ArrowsOver.ofSource_toArrow]
    have heq : arrowSliceZero e ≫ overcategoryArrow (SSet.const y) =
        pointSliceMap (arrowEndpoint X 0) (arrowVertexOfEdge e) ≫
          overcategoryArrow (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) (arrowVertexOfEdge e))) := by
      have key {a b : X _⦋0⦌} (h : a = b) :
          (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X)) h)).hom ≫
            overcategoryArrow (SSet.const b) = overcategoryArrow (SSet.const a) := by
        subst h; simp
      exact (Category.assoc _ _ _).trans (congrArg _ (key (arrowVertexOfEdge_endpoint_zero e)))
    rw [heq, SliceClassification.pointSliceMap_overcategoryArrow, swapArrow, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_right, ← Category.assoc]
    have h1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₀) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ snd (arrowSlice e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ fst (arrowSlice e) Δ[1])) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ arrowSlice e)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
    rw [h1]
    have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] ⊗ arrowSlice e)) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ arrowSlice e) 0 := rfl
    rw [h2]
    change uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e))) ≫ arrowEndpoint X 0 = _
    rw [← uncurry_natural_right]
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_snd, Category.assoc,
      ArrowsOver.ofSource_toInterval, SSet.ι₀_snd, SSet.comp_const]

omit [X.Quasicategory] in
private theorem ι₁_arrowSliceNatural {y z : X _⦋0⦌} (e : Edge y z) :
    SSet.ι₁ ≫ arrowSliceNatural e = arrowSliceOne e ≫ ArrowsOver.ofTarget e := by
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_fst, Category.assoc,
      ArrowsOver.ofTarget_toArrow]
    have heq : arrowSliceOne e ≫ overcategoryArrow (SSet.const z) =
        pointSliceMap (arrowEndpoint X 1) (arrowVertexOfEdge e) ≫
          overcategoryArrow (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) (arrowVertexOfEdge e))) := by
      have key {a b : X _⦋0⦌} (h : a = b) :
          (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X)) h)).hom ≫
            overcategoryArrow (SSet.const b) = overcategoryArrow (SSet.const a) := by
        subst h; simp
      exact (Category.assoc _ _ _).trans (congrArg _ (key (arrowVertexOfEdge_endpoint_one e)))
    rw [heq, SliceClassification.pointSliceMap_overcategoryArrow, swapArrow, ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_right, ← Category.assoc]
    have h1 : ((Δ[1] : SSet.{u + 1}) ◁ SSet.ι₁) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ snd (arrowSlice e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ fst (arrowSlice e) Δ[1])) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] ⊗ arrowSlice e)) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
    rw [h1]
    have h2 : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] ⊗ arrowSlice e)) =
        LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := Δ[1] ⊗ arrowSlice e) 1 := rfl
    rw [h2]
    change uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e))) ≫ arrowEndpoint X 1 = _
    rw [← uncurry_natural_right]
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_snd, Category.assoc,
      ArrowsOver.ofTarget_toInterval, SSet.ι₁_snd, SSet.comp_const]

/-- The edge in `ArrowsOver e` induced by a vertex `a` of `Fun(Δ[1], X)_{/e}`. -/
private def arrowSliceEdge {y z : X _⦋0⦌} (e : Edge y z) (a : (arrowSlice e) _⦋0⦌) :
    Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) ((arrowSliceZero e).app (op ⦋0⦌) a))
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) ((arrowSliceOne e).app (op ⦋0⦌) a)) :=
  Edge.mk (SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge a ≫ arrowSliceNatural e))
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_one_intervalEdge,
        Category.assoc, ι₀_arrowSliceNatural, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)
    (by
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SlicePullback.δ_zero_intervalEdge,
        Category.assoc, ι₁_arrowSliceNatural, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl)

omit [X.Quasicategory] in
/-- Naturality of `arrowSliceEdge` along any edge `σ : Edge a b` in `Fun(Δ[1], X)_{/e}`. -/
private theorem arrowSliceEdge_naturality {y z : X _⦋0⦌} (e : Edge y z)
    {a b : (arrowSlice e) _⦋0⦌} (σ : Edge a b) :
    homMk (arrowSliceEdge e a) ≫ homMk ((σ.map (arrowSliceOne e)).map (ArrowsOver.ofTarget e)) =
      homMk ((σ.map (arrowSliceZero e)).map (ArrowsOver.ofSource e)) ≫
        homMk (arrowSliceEdge e b) := by
  let σ' : (Δ[1] : SSet.{u + 1}) ⟶ arrowSlice e := SSet.yonedaEquiv.symm σ.edge
  let s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ ArrowsOver e :=
    lift (snd _ _ ≫ σ') (fst _ _) ≫ arrowSliceNatural e
  have hfst (i : Fin 2) :
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ s =
        IntervalCorrespondence.intervalEdge (σ'.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) ≫
          arrowSliceNatural e := by
    rw [← Category.assoc, comp_lift, lift_snd_assoc, lift_fst, SSet.const_comp]
  refine homMk_comp_eq_of_square (s := s) ?_ ?_ ?_ ?_
  · rw [hfst, SlicePullback.edge_app_zero]
    exact Equiv.symm_apply_apply _ _
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, ← ι₀_arrowSliceNatural, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc, ← ι₁_arrowSliceNatural, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [hfst, SlicePullback.edge_app_one]
    exact Equiv.symm_apply_apply _ _

omit [X.Quasicategory] in
/-- The `ArrowsOver.source e` projection of `arrowSliceEdge e a` is the arrow vertex of `a`. -/
private theorem arrowSliceEdge_map_source {y z : X _⦋0⦌} (e : Edge y z) (a : (arrowSlice e) _⦋0⦌) :
    ((arrowSliceEdge e a).map (ArrowsOver.source e)).edge =
      (arrowVertexEdge ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  have hye : SSet.yonedaEquiv.symm (arrowSliceEdge e a).edge =
      IntervalCorrespondence.intervalEdge a ≫ arrowSliceNatural e :=
    Equiv.symm_apply_apply _ _
  rw [hye, Category.assoc, ArrowsOver.source, arrowSliceNatural, pullback.lift_fst_assoc, swapArrow,
    LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  have h1 : IntervalCorrespondence.intervalEdge a ≫
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := arrowSlice e ⊗ Δ[1]) 0 ≫
      lift (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ snd (arrowSlice e) Δ[1])
        (lift (fst (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]))
          (snd (Δ[1] : SSet.{u + 1}) (arrowSlice e ⊗ Δ[1]) ≫ fst (arrowSlice e) Δ[1])) =
      lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
        ((Δ[1] : SSet.{u + 1}) ◁
          (SSet.yonedaEquiv.symm a ≫
            LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := arrowSlice e) 0)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge,
        LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge,
          LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
      · simp [IntervalCorrespondence.intervalEdge,
          LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.yonedaEquiv_symm_zero]
  have h1' := congrArg
    (· ≫ uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e))))) h1
  simp only [Category.assoc] at h1' ⊢
  rw [h1', ← uncurry_natural_left]
  have h2 : SSet.yonedaEquiv.symm a ≫
      LeanFormalizations.Quasicategories.leftCylinderEndpoint (T := arrowSlice e) 0 ≫
      uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e))) =
      SSet.yonedaEquiv.symm ((simplicialOvercategoryProjection _).app (op ⦋0⦌) a) := by
    change SSet.yonedaEquiv.symm a ≫
      overcategoryArrow (SSet.const (arrowVertexOfEdge e)) ≫ arrowEndpoint _ 0 = _
    rw [overcategoryArrow_source, SSet.yonedaEquiv_symm_comp]
  rw [Category.assoc, h2]
  exact (arrowVertexEdge_edge_eq _).symm ▸ (Equiv.symm_apply_apply _ _).symm

omit [X.Quasicategory] in
/-- On `cotensorEvaluation Q hQ k`, `arrowSliceEdge e` equals `sphereCotensorOverEdge hQ k`. -/
private theorem arrowSliceEdge_cotensorEvaluation {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    (arrowSliceEdge e (cotensorEvaluation Q hQ k)).edge =
      (sphereCotensorOverEdge hQ k).edge := by
  apply SSet.yonedaEquiv.symm.injective
  have hye₁ : SSet.yonedaEquiv.symm (arrowSliceEdge e (cotensorEvaluation Q hQ k)).edge =
      IntervalCorrespondence.intervalEdge (cotensorEvaluation Q hQ k) ≫ arrowSliceNatural e :=
    Equiv.symm_apply_apply _ _
  have hye₂ : SSet.yonedaEquiv.symm (sphereCotensorOverEdge hQ k).edge =
      SSet.yonedaEquiv.symm (isSquareWithSides_sphereCotensorSquare hQ k).overEdge.edge := rfl
  rw [hye₁, hye₂, IsSquareWithSides.yonedaEquiv_symm_overEdge]
  apply pullback.hom_ext
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_fst, pullback.lift_fst, swapArrow,
      ← curry_natural_left]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_curry, sphereCotensorSquare, ← Category.assoc]
    have hcone : SSet.yonedaEquiv.symm (coneEvalEdge Q hQ k).edge =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
          uncurry (SSet.yonedaEquiv.symm (cotensorEvaluation Q hQ k) ≫
            overcategoryArrow (SSet.const (arrowVertexOfEdge e))) := by
      have h1 : SSet.yonedaEquiv.symm (cotensorEvaluation Q hQ k) ≫
          overcategoryArrow (SSet.const (arrowVertexOfEdge e)) =
          SSet.yonedaEquiv.symm
            ((overcategoryArrow (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
              (cotensorEvaluation Q hQ k)) := SSet.yonedaEquiv_symm_comp _ _
      rw [h1]
      have h2 : (coneEvalEdge Q hQ k).edge =
          (arrowVertexEdge ((overcategoryArrow (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
            (cotensorEvaluation Q hQ k))).edge := by
        rw [arrowVertexEdge_overcategoryArrow, cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
          overVertexEdgeStruct_overcategoryVertex]
      rw [h2, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
      rfl
    have h4 : uncurry (SSet.yonedaEquiv.symm (coneEvalEdge Q hQ k).edge) =
        ((Δ[1] : SSet.{u + 1}) ◁ lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((Δ[1] : SSet.{u + 1}) ◁
          ((Δ[1] : SSet.{u + 1}) ◁ SSet.yonedaEquiv.symm (cotensorEvaluation Q hQ k))) ≫
        uncurry (uncurry (overcategoryArrow (SSet.const (arrowVertexOfEdge e)))) := by
      rw [hcone, uncurry_natural_left, uncurry_natural_left, uncurry_natural_left]
    rw [← coneEvalEdge_spec Q hQ k, h4, ← Category.assoc, ← Category.assoc]
    congr 1
  · rw [Category.assoc, arrowSliceNatural, pullback.lift_snd, pullback.lift_snd,
      IntervalCorrespondence.intervalEdge, lift_snd]

omit [X.Quasicategory] in
private theorem eqToIso_slice_cotensorEvaluation {S : SSet.{u + 1}} {a b : X _⦋0⦌} (h : a = b)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ X}
    (hq₁ : simplicialJoinInr _ _ ≫ q = SSet.const a)
    (hq₂ : simplicialJoinInr _ _ ≫ q = SSet.const b) (k : S _⦋0⦌) :
    (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      h)).hom.app (op ⦋0⦌) (cotensorEvaluation q hq₁ k) = cotensorEvaluation q hq₂ k := by
  subst h
  rfl

omit [X.Quasicategory] in
private theorem arrowSliceZero_cotensorEvaluation {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    (arrowSliceZero e).app (op ⦋0⦌) (cotensorEvaluation Q hQ k) =
      cotensorEvaluation (Q ≫ arrowEndpoint X 0) (sphereCotensorArrowCone_base_zero hQ) k := by
  have hQ0 : simplicialJoinInr _ _ ≫ Q ≫ arrowEndpoint X 0 =
      SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) (arrowVertexOfEdge e)) := by
    rw [← Category.assoc, hQ, SSet.const_comp]
  dsimp only [arrowSliceZero]
  change (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (arrowVertexOfEdge_endpoint_zero e))).hom.app (op ⦋0⦌)
    ((pointSliceMap (arrowEndpoint X 0) (arrowVertexOfEdge e)).app (op ⦋0⦌)
      (cotensorEvaluation Q hQ k)) = _
  rw [pointSliceMap_cotensorEvaluation (arrowEndpoint X 0) hQ hQ0 k]
  exact eqToIso_slice_cotensorEvaluation (arrowVertexOfEdge_endpoint_zero e) hQ0 _ k

omit [X.Quasicategory] in
private theorem arrowSliceOne_cotensorEvaluation {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    (arrowSliceOne e).app (op ⦋0⦌) (cotensorEvaluation Q hQ k) =
      cotensorEvaluation (Q ≫ arrowEndpoint X 1) (sphereCotensorArrowCone_base_one hQ) k := by
  have hQ1 : simplicialJoinInr _ _ ≫ Q ≫ arrowEndpoint X 1 =
      SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) (arrowVertexOfEdge e)) := by
    rw [← Category.assoc, hQ, SSet.const_comp]
  dsimp only [arrowSliceOne]
  change (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (arrowVertexOfEdge_endpoint_one e))).hom.app (op ⦋0⦌)
    ((pointSliceMap (arrowEndpoint X 1) (arrowVertexOfEdge e)).app (op ⦋0⦌)
      (cotensorEvaluation Q hQ k)) = _
  rw [pointSliceMap_cotensorEvaluation (arrowEndpoint X 1) hQ hQ1 k]
  exact eqToIso_slice_cotensorEvaluation (arrowVertexOfEdge_endpoint_one e) hQ1 _ k

private theorem arrowSlice_cotensorComparison_side {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (_hlim₁ : IsLimitDiagram Q₁)
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (_hlim₂ : IsLimitDiagram Q₂)
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌)
    (em : Edge (coneSliceVertex Q₁ hQ₁) (coneSliceVertex Q₂ hQ₂))
    (i : Fin 2) {x : X _⦋0⦌}
    (hx : (arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e) = x)
    (h₁ : simplicialJoinInr _ _ ≫ Q₁ ≫ arrowEndpoint X i = SSet.const x)
    (hl₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X i))
    (h₂ : simplicialJoinInr _ _ ≫ Q₂ ≫ arrowEndpoint X i = SSet.const x)
    (hl₂ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X i)) :
    let rArr := constantSliceRestrict (arrowVertexOfEdge e)
      (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ ∂Δ[n + 1])
    let σ : Edge (cotensorEvaluation Q₁ hQ₁ k) (cotensorEvaluation Q₂ hQ₂ k) :=
      (em.map rArr).ofEq (constantSliceRestrict_coneSliceVertex _ hQ₁)
        (constantSliceRestrict_coneSliceVertex _ hQ₂)
    let F_i : arrowSlice e ⟶ simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
      pointSliceMap (arrowEndpoint X i) (arrowVertexOfEdge e) ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X)) hx)).hom
    have h1_v : F_i.app (op ⦋0⦌) (cotensorEvaluation Q₁ hQ₁ k) =
        cotensorEvaluation (Q₁ ≫ arrowEndpoint X i) h₁ k := by
      have hQ₁i : simplicialJoinInr _ _ ≫ Q₁ ≫ arrowEndpoint X i =
          SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) := by
        rw [← Category.assoc, hQ₁, SSet.const_comp]
      dsimp only [F_i]
      change (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hx)).hom.app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X i) (arrowVertexOfEdge e)).app (op ⦋0⦌)
          (cotensorEvaluation Q₁ hQ₁ k)) = _
      rw [pointSliceMap_cotensorEvaluation (arrowEndpoint X i) hQ₁ hQ₁i k]
      exact eqToIso_slice_cotensorEvaluation hx hQ₁i h₁ k
    have h2_v : F_i.app (op ⦋0⦌) (cotensorEvaluation Q₂ hQ₂ k) =
        cotensorEvaluation (Q₂ ≫ arrowEndpoint X i) h₂ k := by
      have hQ₂i : simplicialJoinInr _ _ ≫ Q₂ ≫ arrowEndpoint X i =
          SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) := by
        rw [← Category.assoc, hQ₂, SSet.const_comp]
      dsimp only [F_i]
      change (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ X))
          hx)).hom.app (op ⦋0⦌)
        ((pointSliceMap (arrowEndpoint X i) (arrowVertexOfEdge e)).app (op ⦋0⦌)
          (cotensorEvaluation Q₂ hQ₂ k)) = _
      rw [pointSliceMap_cotensorEvaluation (arrowEndpoint X i) hQ₂ hQ₂i k]
      exact eqToIso_slice_cotensorEvaluation hx hQ₂i h₂ k
    letI : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    homMk ((σ.map F_i).ofEq h1_v h2_v) =
      (cotensorComparisonIso h₁ hl₁ h₂ hl₂ k).hom := by
  intro rArr σ F_i h1_v h2_v
  subst hx
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : (simplicialOvercategory (SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) :
      (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hbase : (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) ≫
      arrowEndpoint X i = SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) :=
    SSet.const_comp _ _
  let Φ : simplicialOvercategory (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) ⟶
      simplicialOvercategory (SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e)) :
        (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X) :=
    simplicialOvercategoryPostcomp _ (arrowEndpoint X i) ≫
      (eqToIso (congrArg simplicialOvercategory hbase)).hom
  have hΦ_v {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr}
      (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
      (hQi : simplicialJoinInr _ _ ≫ Q ≫ arrowEndpoint X i =
        SSet.const ((arrowEndpoint X i).app (op ⦋0⦌) (arrowVertexOfEdge e))) :
      Φ.app (op ⦋0⦌) (coneSliceVertex Q hQ) = coneSliceVertex (Q ≫ arrowEndpoint X i) hQi := by
    have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X} (hd : d₁ = d₂)
        (Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ X)
        (hQ'₁ : simplicialJoinInr _ _ ≫ Q' = d₁) (hQ'₂ : simplicialJoinInr _ _ ≫ Q' = d₂) :
        (eqToIso (congrArg simplicialOvercategory hd)).hom.app (op ⦋0⦌)
          (coneSliceVertex Q' hQ'₁) = coneSliceVertex Q' hQ'₂ := by
      subst hd; rfl
    have hpost : (simplicialOvercategoryPostcomp _ (arrowEndpoint X i)).app (op ⦋0⦌)
        (coneSliceVertex Q hQ) = coneSliceVertex (Q ≫ arrowEndpoint X i) (by rw [← Category.assoc, hQ]) := by
      apply (simplicialOvercategoryVertexEquiv _).injective
      apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
        simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
        coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    dsimp only [Φ]
    change (eqToIso (congrArg simplicialOvercategory hbase)).hom.app (op ⦋0⦌)
      ((simplicialOvercategoryPostcomp _ (arrowEndpoint X i)).app (op ⦋0⦌)
        (coneSliceVertex Q hQ)) = _
    rw [hpost]
    exact key hbase _ _ _
  have hComm : rArr ≫ F_i = Φ ≫ constantSliceRestrict _ (SSet.const k) := by
    have hFi_eq : F_i = pointSliceMap (arrowEndpoint X i) (arrowVertexOfEdge e) := by
      dsimp only [F_i]
      simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
    rw [hFi_eq]
    have hEqHom {S : SSet.{u + 1}} {d₁ d₂ : S ⟶ X} (hd : d₁ = d₂)
        {A : SSet.{u + 1}} (f : A ⟶ simplicialOvercategory d₁) :
        (simplicialOvercategoryHomEquiv d₂ A (f ≫ (eqToIso (congrArg simplicialOvercategory hd)).hom)).1 =
          (simplicialOvercategoryHomEquiv d₁ A f).1 := by
      subst hd; simp
    apply (simplicialOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    dsimp only [Φ, rArr, pointSliceMap]
    rw [homEquiv_constantSliceRestrict, hEqHom hbase,
      ← Category.id_comp (simplicialOvercategoryPostcomp _ _),
      simplicialOvercategoryHomEquiv_postcomp,
      simplicialOvercategoryHomEquiv_change,
      ← Category.id_comp (constantSliceRestrict (arrowVertexOfEdge e) _),
      homEquiv_constantSliceRestrict]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have t₂ := ((SimplicialMap.isHFinal_iff_isFinal _).2
    (isFinal_coneSliceVertex hl₂ h₂)).isTerminal_homotopyCategory.some
  have hΦ_eq : homMk ((em.map Φ).ofEq (hΦ_v hQ₁ h₁) (hΦ_v hQ₂ h₂)) =
      (limitConeIso h₁ hl₁ h₂ hl₂).hom := t₂.hom_ext _ _
  dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom,
    homotopyCategoryMap]
  rw [← hΦ_eq]
  have hEdgeEq {a a' b b' : (simplicialOvercategory (SSet.const ((arrowEndpoint X i).app (op ⦋0⦌)
      (arrowVertexOfEdge e)) : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
      (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b') (he : e₁.edge = e₂.edge) :
      homMk e₂ = eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hb) := by
    subst ha hb
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
  exact hEdgeEq (constantSliceRestrict_coneSliceVertex _ h₁)
    (constantSliceRestrict_coneSliceVertex _ h₂) _ _
    (ConcreteCategory.congr_hom (NatTrans.congr_app hComm (op ⦋1⦌)) em.edge).symm

private theorem arrowSlice_cotensorComparison {n : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1))
    (k : (∂Δ[n + 1] : SSet.{u + 1}) _⦋0⦌) :
    homMk (sphereCotensorOverEdge hQ₁ k) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁
            (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ k).hom =
      homotopyCategoryMap (ArrowsOver.ofSource e)
          (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
            (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀ k).hom ≫
        homMk (sphereCotensorOverEdge hQ₂ k) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (simplicialOvercategory (SSet.const (arrowVertexOfEdge e) :
    (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em, -⟩ := exists_edge_of_homotopyCategory_hom (limitConeIso hQ₁ hlim₁ hQ₂ hlim₂).hom
  let rArr := constantSliceRestrict (arrowVertexOfEdge e) (SSet.const k : (Δ[0] : SSet.{u + 1}) ⟶ ∂Δ[n + 1])
  let σ : Edge (cotensorEvaluation Q₁ hQ₁ k) (cotensorEvaluation Q₂ hQ₂ k) :=
    (em.map rArr).ofEq (constantSliceRestrict_coneSliceVertex _ hQ₁)
      (constantSliceRestrict_coneSliceVertex _ hQ₂)
  have h0 := arrowSlice_cotensorComparison_side hQ₁ hlim₁ hQ₂ hlim₂ k em 0
    (arrowVertexOfEdge_endpoint_zero e) (sphereCotensorArrowCone_base_zero hQ₁)
    hlim₁₀ (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀
  have h1 := arrowSlice_cotensorComparison_side hQ₁ hlim₁ hQ₂ hlim₂ k em 1
    (arrowVertexOfEdge_endpoint_one e) (sphereCotensorArrowCone_base_one hQ₁)
    hlim₁₁ (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁
  have hnat := arrowSliceEdge_naturality e σ
  have hTrans {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : (ArrowsOver e) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
      {ab₁ : Edge a₁ b₁} {ab₂ : Edge a₂ b₂} (hab : ab₁.edge = ab₂.edge)
      {bd₁ : Edge b₁ d₁} {bd₂ : Edge b₂ d₂} (hbd : bd₁.edge = bd₂.edge)
      {ac₁ : Edge a₁ c₁} {ac₂ : Edge a₂ c₂} (hac : ac₁.edge = ac₂.edge)
      {cd₁ : Edge c₁ d₁} {cd₂ : Edge c₂ d₂} (hcd : cd₁.edge = cd₂.edge)
      (h : homMk ab₁ ≫ homMk bd₁ = homMk ac₁ ≫ homMk cd₁) :
      homMk ab₂ ≫ homMk bd₂ = homMk ac₂ ≫ homMk cd₂ := by
    subst ha hb hc hd
    rw [← Edge.ext hab, ← Edge.ext hbd, ← Edge.ext hac, ← Edge.ext hcd]
    exact h
  rw [← h0, ← h1]
  exact hTrans
    (congrArg ((ArrowsOver.ofSource e).app (op ⦋0⦌)) (arrowSliceZero_cotensorEvaluation hQ₁ k))
    (congrArg ((ArrowsOver.ofTarget e).app (op ⦋0⦌)) (arrowSliceOne_cotensorEvaluation hQ₁ k))
    (congrArg ((ArrowsOver.ofSource e).app (op ⦋0⦌)) (arrowSliceZero_cotensorEvaluation hQ₂ k))
    (congrArg ((ArrowsOver.ofTarget e).app (op ⦋0⦌)) (arrowSliceOne_cotensorEvaluation hQ₂ k))
    (arrowSliceEdge_cotensorEvaluation hQ₁ k) rfl rfl
    (arrowSliceEdge_cotensorEvaluation hQ₂ k) hnat

/-- Independence of `canonicalSphereHomotopyGroupTotalMap` from the choice of pointwise-limit
arrow cone `Q` over a fixed edge `e : Edge y z`. -/
theorem canonicalSphereHomotopyGroupTotalMap_eq_of_cone
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₁ hlim₁₀ hlim₁₁ =
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₂ hlim₂₀ hlim₂₁ := by
  have hlim₁ : IsLimitDiagram Q₁ := isLimitDiagram_functor_of_pointwise Q₁ fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact hlim₁₀
    · exact hlim₁₁
  have hlim₂ : IsLimitDiagram Q₂ := isLimitDiagram_functor_of_pointwise Q₂ fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact hlim₂₀
    · exact hlim₂₁
  let k := boundaryLastVertex (m + 1)
  have hComp := arrowSlice_cotensorComparison hQ₂ hlim₂ hlim₂₀ hlim₂₁ hQ₁ hlim₁ hlim₁₀ hlim₁₁ k
  have hIsoTrans {a : X _⦋0⦌}
      {r₁ r₂ r₃ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
      (hr₁ : simplicialJoinInr _ _ ≫ r₁ = SSet.const a) (hl₁ : IsLimitDiagram r₁)
      (hr₂ : simplicialJoinInr _ _ ≫ r₂ = SSet.const a) (hl₂ : IsLimitDiagram r₂)
      (hr₃ : simplicialJoinInr _ _ ≫ r₃ = SSet.const a) (hl₃ : IsLimitDiagram r₃) :
      letI : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (cotensorComparisonIso hr₁ hl₁ hr₂ hl₂ k).hom ≫
        (cotensorComparisonIso hr₂ hl₂ hr₃ hl₃ k).hom =
      (cotensorComparisonIso hr₁ hl₁ hr₃ hl₃ k).hom := by
    let : (simplicialOvercategory (SSet.const a : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have t₃ := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hl₃ hr₃)).isTerminal_homotopyCategory.some
    have hcomp : (limitConeIso hr₁ hl₁ hr₂ hl₂).hom ≫ (limitConeIso hr₂ hl₂ hr₃ hl₃).hom =
        (limitConeIso hr₁ hl₁ hr₃ hl₃).hom := t₃.hom_ext _ _
    dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homotopyCategoryMap _ _), ← homotopyCategoryMap_comp, hcomp]
  let hEx₁ := existsUnique_sphereHomotopyGroupOverEdge hX hQ₁ k
    (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀)
    (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁)
    (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀)
    piZ.isTruncatedObject
  let hEx₂ := existsUnique_sphereHomotopyGroupOverEdge hX hQ₂ k
    (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀)
    (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁)
    (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀)
    piZ.isTruncatedObject
  let ψ₁ := hEx₁.choose
  have hψ₁ : homotopyCategoryMap (ArrowsOver.ofSource e)
      (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀)) ≫ ψ₁ =
      homMk (sphereCotensorOverEdge hQ₁ k) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁)) :=
    hEx₁.choose_spec.1
  have hψ₁_eq_ψ₂ : ψ₁ = hEx₂.choose := by
    refine hEx₂.choose_spec.2 ψ₁ ?_
    dsimp only
    have hτy : homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀) =
        (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀
          (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀ k).hom ≫
        homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀) := by
      rw [piY.homMk_transportedTruncation, piY.homMk_transportedTruncation, ← Category.assoc,
        hIsoTrans]
    have hτz : homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁) =
        (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ₂) hlim₂₁
          (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁ k).hom ≫
        homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ₁) hlim₁₁) := by
      rw [piZ.homMk_transportedTruncation, piZ.homMk_transportedTruncation, ← Category.assoc,
        hIsoTrans]
    rw [hτy, homotopyCategoryMap_comp, Category.assoc, hψ₁, ← Category.assoc, ← hComp,
      Category.assoc, ← homotopyCategoryMap_comp, ← hτz]
  unfold canonicalSphereHomotopyGroupTotalMap sphereHomotopyGroupTotalMap
  exact congrArg (fun ψ ↦ eqToHom _ ≫ homotopyCategoryMap (ArrowsOver.source e) ψ ≫ eqToHom _)
    hψ₁_eq_ψ₂

/-- Characterizing `canonicalSphereHomotopyGroupTotalMap` by any morphism `ψ` in `ArrowsOver e`
satisfying the defining uniqueness square, without unfolding `existsUnique_sphereHomotopyGroupOverEdge`
at callers. -/
private theorem canonicalSphereHomotopyGroupTotalMap_eq_of_unique
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y z : X _⦋0⦌} {e : Edge y z}
    (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1))
    (ψ : HomotopyCategory.mk ((ArrowsOver.ofSource e).app (op ⦋0⦌) piY.t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e).app (op ⦋0⦌) piZ.t))
    (hψ : homotopyCategoryMap (ArrowsOver.ofSource e)
        (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)) ≫ ψ =
      homMk (sphereCotensorOverEdge hQ (boundaryLastVertex (m + 1))) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e)
          (homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁))) :
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofSource_source e) (op ⦋0⦌)) piY.t).symm) ≫
      homotopyCategoryMap (ArrowsOver.source e) ψ ≫
      eqToHom (congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom
        (NatTrans.congr_app (ArrowsOver.ofTarget_source e) (op ⦋0⦌)) piZ.t)) := by
  let hEx := existsUnique_sphereHomotopyGroupOverEdge hX hQ (boundaryLastVertex (m + 1))
    (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ) hlim₁)
    (piY.isLocalizationMorphism_transportedTruncation (sphereCotensorArrowCone_base_zero hQ) hlim₀)
    piZ.isTruncatedObject
  have hEq : hEx.choose = ψ := (hEx.choose_spec.2 ψ hψ).symm
  unfold canonicalSphereHomotopyGroupTotalMap sphereHomotopyGroupTotalMap
  exact congrArg (fun u ↦ eqToHom _ ≫ homotopyCategoryMap (ArrowsOver.source e) u ≫ eqToHom _) hEq

/-- Helper: composing two `pointSliceMap`s connected by an `eqToIso` on vertices. -/
private theorem pointSliceMap_comp_eqToIso_comp {A B C : SSet.{u + 1}}
    (F : A ⟶ B) (G : B ⟶ C) (a : A _⦋0⦌) {b : B _⦋0⦌} (hb : F.app (op ⦋0⦌) a = b)
    {c : C _⦋0⦌} (hc : G.app (op ⦋0⦌) b = c)
    (H : A ⟶ C) (hFG : F ≫ G = H) (hHc : H.app (op ⦋0⦌) a = c) :
    (pointSliceMap F a ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ B))
          hb)).hom) ≫
      pointSliceMap G b ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ C))
          hc)).hom =
      pointSliceMap H a ≫
        (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ C))
          hHc)).hom := by
  subst hb hc hFG
  have hEqHom {Y : SSet.{u + 1}} {v₁ v₂ : Y _⦋0⦌} (hv : v₁ = v₂) {S : SSet.{u + 1}}
      (f : S ⟶ simplicialOvercategory (SSet.const v₁ : (Δ[0] : SSet.{u + 1}) ⟶ Y)) :
      (simplicialOvercategoryHomEquiv (SSet.const v₂) S
        (f ≫ (eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ Y))
          hv)).hom)).1 = (simplicialOvercategoryHomEquiv (SSet.const v₁) S f).1 := by
    subst hv; simp
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  dsimp only [pointSliceMap]
  simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  rw [simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (simplicialOvercategoryChange (SSet.const a) (𝟙 _) F _),
    simplicialOvercategoryHomEquiv_change,
    ← Category.id_comp (simplicialOvercategoryChange (SSet.const a) (𝟙 _) (F ≫ G) _),
    simplicialOvercategoryHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]

/-- Helper: `pointSliceMap (𝟙 A) a = 𝟙 _`. -/
private theorem pointSliceMap_id {A : SSet.{u + 1}} (a : A _⦋0⦌) :
    pointSliceMap (𝟙 A) a = 𝟙 (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ A)) := by
  apply (simplicialOvercategoryHomEquiv _ _).injective
  apply Subtype.ext
  dsimp only [pointSliceMap]
  rw [← Category.id_comp (simplicialOvercategoryChange _ _ _ _),
    simplicialOvercategoryHomEquiv_change]
  simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  rfl

/-- Helper: transport a commutative square of edges in a quasicategory along endpoint equalities
and underlying `1`-simplex equalities. -/
private theorem homMk_square_transport {C : SSet.{u + 1}} [C.Quasicategory]
    {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : C _⦋0⦌}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
    {ab₁ : Edge a₁ b₁} {ab₂ : Edge a₁ b₁} (hab : ab₁.edge = ab₂.edge)
    {bd₁ : Edge b₁ d₁} {bd₂ : Edge b₂ d₂} (hbd : bd₁.edge = bd₂.edge)
    {ac₁ : Edge a₁ c₁} {ac₂ : Edge a₂ c₂} (hac : ac₁.edge = ac₂.edge)
    {cd₁ : Edge c₁ d₁} {cd₂ : Edge c₂ d₂} (hcd : cd₁.edge = cd₂.edge)
    (h : homMk ab₁ ≫ homMk bd₁ = homMk ac₁ ≫ homMk cd₁) :
    eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk ac₂ ≫ homMk cd₂ =
      homMk ab₂ ≫ eqToHom (congrArg HomotopyCategory.mk hb) ≫ homMk bd₂ := by
  subst ha hb hc hd
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Edge.ext hab, ← Edge.ext hbd, ← Edge.ext hac, ← Edge.ext hcd]
  exact h.symm

private def constArrowMap (X : SSet.{u + 1}) : X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
  curry (snd (Δ[1] : SSet.{u + 1}) X)

private theorem constArrowMap_eval (X : SSet.{u + 1}) (i : Fin 2) :
    constArrowMap X ≫ arrowEndpoint X i = 𝟙 X := by
  dsimp only [constArrowMap]
  rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
  simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]

private theorem constArrowMap_vertex (X : SSet.{u + 1}) (v : X _⦋0⦌) :
    (constArrowMap X).app (op ⦋0⦌) v = arrowVertexOfEdge (Edge.id v) := by
  rw [arrowVertexOfEdge_eq]
  have hunit : (SSet.unitHomEquiv X).symm v ≫ constArrowMap X =
      curry' (SSet.yonedaEquiv.symm (Edge.id v).edge) := by
    dsimp only [constArrowMap]
    rw [← curry_natural_left, whiskerLeft_snd]
    apply uncurry_injective
    rw [uncurry_curry, curry', uncurry_curry]
    have hconst : (SSet.yonedaEquiv.symm (Edge.id v).edge : (Δ[1] : SSet.{u + 1}) ⟶ X) =
        SSet.const v := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      change X.map (SimplexCategory.σ (0 : Fin 1)).op v =
        X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v
      exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map φ.op v)
        (Subsingleton.elim _ _)
    rw [hconst]
    ext ⟨j⟩ ⟨a, b⟩
    rfl
  have hcomp := congrArg (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)) hunit
  change (constArrowMap X).app (op ⦋0⦌) ((SSet.unitHomEquiv X) ((SSet.unitHomEquiv X).symm v)) = _ at hcomp
  rwa [Equiv.apply_symm_apply] at hcomp

private theorem homotopyCategoryMap_eqToHom {A B : SSet.{u + 1}}
    (F : A ⟶ B) {a b : A _⦋0⦌} (h : a = b) :
    homotopyCategoryMap F (eqToHom (congrArg HomotopyCategory.mk h)) =
      eqToHom (congrArg (fun v ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) v)) h) := by
  subst h
  simp only [eqToHom_refl]
  exact CategoryTheory.Functor.map_id _ _

set_option maxHeartbeats 800000 in
/-- Helper: characterizing the morphism `ψId` in `ArrowsOver (Edge.id y)` for the constant arrow
cone `piY.q ≫ constArrowMap X`. -/
private theorem canonicalSphereHomotopyGroupTotalMap_id_constArrow
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y : X _⦋0⦌}
    (piY : SphereHomotopyGroupData hX m y)
    (hQid_base : simplicialJoinInr _ _ ≫ (piY.q ≫ constArrowMap X) =
      SSet.const (arrowVertexOfEdge (Edge.id y)))
    (hQid_lim0 : IsLimitDiagram ((piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 0))
    (hQid_lim1 : IsLimitDiagram ((piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX piY piY hQid_base hQid_lim0 hQid_lim1 = 𝟙 _ := by
  let : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let Qid := piY.q ≫ constArrowMap X
  have hQid_0 : Qid ≫ arrowEndpoint X 0 = piY.q := by
    dsimp only [Qid]; rw [Category.assoc, constArrowMap_eval X 0, Category.comp_id]
  have hQid_1 : Qid ≫ arrowEndpoint X 1 = piY.q := by
    dsimp only [Qid]; rw [Category.assoc, constArrowMap_eval X 1, Category.comp_id]
  let eqC := eqToIso (congrArg (fun v ↦ simplicialOvercategory
    (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X))
    (constArrowMap_vertex X y))
  let cSlice : simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X) ⟶
      arrowSlice (Edge.id y) :=
    pointSliceMap (constArrowMap X) y ≫ eqC.hom
  have hcSlice_zero : cSlice ≫ arrowSliceZero (Edge.id y) = 𝟙 _ := by
    refine (pointSliceMap_comp_eqToIso_comp (constArrowMap X) (arrowEndpoint X 0) y
      (constArrowMap_vertex X y) (arrowVertexOfEdge_endpoint_zero (Edge.id y)) (𝟙 X)
      (constArrowMap_eval X 0) rfl).trans ?_
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, pointSliceMap_id]
  have hcSlice_one : cSlice ≫ arrowSliceOne (Edge.id y) = 𝟙 _ := by
    refine (pointSliceMap_comp_eqToIso_comp (constArrowMap X) (arrowEndpoint X 1) y
      (constArrowMap_vertex X y) (arrowVertexOfEdge_endpoint_one (Edge.id y)) (𝟙 X)
      (constArrowMap_eval X 1) rfl).trans ?_
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id, pointSliceMap_id]
  let k := boundaryLastVertex (m + 1)
  have hcSlice_cot : cSlice.app (op ⦋0⦌) (cotensorEvaluation piY.q piY.hq k) =
      cotensorEvaluation Qid hQid_base k := by
    have h1 : (pointSliceMap (constArrowMap X) y).app (op ⦋0⦌) (cotensorEvaluation piY.q piY.hq k) =
        cotensorEvaluation Qid (by rw [← Category.assoc, piY.hq, SSet.const_comp]) k :=
      pointSliceMap_cotensorEvaluation (constArrowMap X) piY.hq _ k
    change eqC.hom.app (op ⦋0⦌) ((pointSliceMap (constArrowMap X) y).app (op ⦋0⦌) _) = _
    rw [h1]
    exact eqToIso_slice_cotensorEvaluation (constArrowMap_vertex X y) _ hQid_base k
  have hcSlice_proj (v : (simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌) :
      (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge (Edge.id y)))).app (op ⦋0⦌)
        (cSlice.app (op ⦋0⦌) v) =
      (constArrowMap X).app (op ⦋0⦌)
        ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) v) := by
    have key {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hv : v₁ = v₂)
        (w : (simplicialOvercategory (SSet.const v₁ : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌) :
        (simplicialOvercategoryProjection (SSet.const v₂)).app (op ⦋0⦌)
          ((eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
            hv)).hom.app (op ⦋0⦌) w) =
        (simplicialOvercategoryProjection (SSet.const v₁)).app (op ⦋0⦌) w := by
      subst hv; rfl
    change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (eqC.hom.app (op ⦋0⦌) ((pointSliceMap (constArrowMap X) y).app (op ⦋0⦌) v)) = _
    rw [key (constArrowMap_vertex X y)]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection (constArrowMap X) y) (op ⦋0⦌)) v
  let τArr : Edge (cotensorEvaluation Qid hQid_base k) (cSlice.app (op ⦋0⦌) piY.t) :=
    (piY.τ.map cSlice).ofEq hcSlice_cot rfl
  have hnat := arrowSliceEdge_naturality (Edge.id y) τArr
  have h0_t : (arrowSliceZero (Edge.id y)).app (op ⦋0⦌) (cSlice.app (op ⦋0⦌) piY.t) = piY.t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hcSlice_zero (op ⦋0⦌)) piY.t
  have h1_t : (arrowSliceOne (Edge.id y)).app (op ⦋0⦌) (cSlice.app (op ⦋0⦌) piY.t) = piY.t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hcSlice_one (op ⦋0⦌)) piY.t
  have h0_cot : (arrowSliceZero (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k) =
      cotensorEvaluation piY.q piY.hq k := by
    rw [← hcSlice_cot]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcSlice_zero (op ⦋0⦌)) _
  have h1_cot : (arrowSliceOne (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k) =
      cotensorEvaluation piY.q piY.hq k := by
    rw [← hcSlice_cot]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hcSlice_one (op ⦋0⦌)) _
  let ψId : HomotopyCategory.mk ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌) piY.t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌) piY.t) :=
    homMk ((arrowSliceEdge (Edge.id y) (cSlice.app (op ⦋0⦌) piY.t)).ofEq
      (congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)) h0_t)
      (congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)) h1_t))
  have hcot_eq {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
      (heq : q' = piY.q) (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y)
      (hl' : IsLimitDiagram q') :
      (cotensorComparisonIso hq' hl' piY.hq piY.hlim k).hom =
        eqToHom (congrArg HomotopyCategory.mk (by subst heq; rfl)) := by
    subst heq
    have t := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex piY.hlim piY.hq)).isTerminal_homotopyCategory.some
    have hid : (limitConeIso hq' hl' piY.hq piY.hlim).hom = 𝟙 _ := t.hom_ext _ _
    dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    rw [hid, show homotopyCategoryMap _ (𝟙 _) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]
    simp
  have hTransportEq {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
      (heq : q' = piY.q) (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const y)
      (hl' : IsLimitDiagram q')
      (hv : cotensorEvaluation q' hq' k = cotensorEvaluation piY.q piY.hq k) :
      homMk (piY.transportedTruncation hq' hl') =
        eqToHom (congrArg HomotopyCategory.mk hv) ≫ homMk piY.τ := by
    rw [piY.homMk_transportedTruncation, hcot_eq heq hq' hl']
  have hψ_spec :
      homotopyCategoryMap (ArrowsOver.ofSource (Edge.id y))
          (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0)) ≫
        ψId =
      homMk (sphereCotensorOverEdge hQid_base (boundaryLastVertex (m + 1))) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id y))
          (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_one hQid_base) hQid_lim1)) := by
    have h0_eq : cotensorEvaluation (Qid ≫ arrowEndpoint X 0)
        (sphereCotensorArrowCone_base_zero hQid_base) k = cotensorEvaluation piY.q piY.hq k :=
      (arrowSliceZero_cotensorEvaluation hQid_base k).symm.trans h0_cot
    have h1_eq : cotensorEvaluation (Qid ≫ arrowEndpoint X 1)
        (sphereCotensorArrowCone_base_one hQid_base) k = cotensorEvaluation piY.q piY.hq k :=
      (arrowSliceOne_cotensorEvaluation hQid_base k).symm.trans h1_cot
    rw [hTransportEq hQid_0 (sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0 h0_eq,
      hTransportEq hQid_1 (sphereCotensorArrowCone_base_one hQid_base) hQid_lim1 h1_eq,
      homotopyCategoryMap_comp, homotopyCategoryMap_comp]
    have hτ0 : ((τArr.map (arrowSliceZero (Edge.id y))).map (ArrowsOver.ofSource (Edge.id y))).edge =
        (piY.τ.map (ArrowsOver.ofSource (Edge.id y))).edge := by
      have h1 : (τArr.map (arrowSliceZero (Edge.id y))).edge = piY.τ.edge := by
        change ((cSlice ≫ arrowSliceZero (Edge.id y)).app (op ⦋1⦌)) piY.τ.edge = piY.τ.edge
        rw [hcSlice_zero]; rfl
      exact congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋1⦌)) h1
    have hτ1 : ((τArr.map (arrowSliceOne (Edge.id y))).map (ArrowsOver.ofTarget (Edge.id y))).edge =
        (piY.τ.map (ArrowsOver.ofTarget (Edge.id y))).edge := by
      have h1 : (τArr.map (arrowSliceOne (Edge.id y))).edge = piY.τ.edge := by
        change ((cSlice ≫ arrowSliceOne (Edge.id y)).app (op ⦋1⦌)) piY.τ.edge = piY.τ.edge
        rw [hcSlice_one]; rfl
      exact congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋1⦌)) h1
    rw [homotopyCategoryMap_eqToHom (ArrowsOver.ofSource (Edge.id y)) h0_eq,
      homotopyCategoryMap_eqToHom (ArrowsOver.ofTarget (Edge.id y)) h1_eq,
      Category.assoc (eqToHom _)]
    have hEqA : (ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)
        ((arrowSliceZero (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k)) =
        (ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation piY.q piY.hq k) :=
      congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)) h0_cot
    have hEqB : (ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)
        ((arrowSliceOne (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k)) =
        (ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation piY.q piY.hq k) :=
      congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)) h1_cot
    have hEqA0 : (ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)
        (cotensorEvaluation (Qid ≫ arrowEndpoint X 0)
          (sphereCotensorArrowCone_base_zero hQid_base) k) =
        (ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)
          ((arrowSliceZero (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k)) :=
      congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌))
        (arrowSliceZero_cotensorEvaluation hQid_base k).symm
    have hEqB0 : (ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)
        (cotensorEvaluation (Qid ≫ arrowEndpoint X 1)
          (sphereCotensorArrowCone_base_one hQid_base) k) =
        (ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)
          ((arrowSliceOne (Edge.id y)).app (op ⦋0⦌) (cotensorEvaluation Qid hQid_base k)) :=
      congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌))
        (arrowSliceOne_cotensorEvaluation hQid_base k).symm
    let eS := (sphereCotensorOverEdge hQid_base k).ofEq hEqA0 hEqB0
    have hSq : eqToHom (congrArg HomotopyCategory.mk hEqA) ≫
        homotopyCategoryMap (ArrowsOver.ofSource (Edge.id y)) (homMk piY.τ) ≫ ψId =
        homMk eS ≫ eqToHom (congrArg HomotopyCategory.mk hEqB) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget (Edge.id y)) (homMk piY.τ) := by
      rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
      exact homMk_square_transport hEqA hEqB
        (congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)) h0_t)
        (congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)) h1_t)
        (arrowSliceEdge_cotensorEvaluation hQid_base k) hτ1 hτ0 rfl hnat
    have hCast {a₁ a₂ b₁ b₂ c d e' : (ArrowsOver (Edge.id y)) _⦋0⦌}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (ha' : a₂ = c) (hb' : b₂ = d)
        (f : Edge a₁ b₁) (u : HomotopyCategory.mk c ⟶ HomotopyCategory.mk e')
        (v : HomotopyCategory.mk d ⟶ HomotopyCategory.mk e')
        (h : eqToHom (congrArg HomotopyCategory.mk ha') ≫ u =
          homMk (f.ofEq ha hb) ≫ eqToHom (congrArg HomotopyCategory.mk hb') ≫ v) :
        eqToHom (congrArg HomotopyCategory.mk (ha.trans ha')) ≫ u =
          homMk f ≫ eqToHom (congrArg HomotopyCategory.mk (hb.trans hb')) ≫ v := by
      subst ha hb
      rw [show f.ofEq rfl rfl = f from Edge.ext rfl] at h
      exact h
    dsimp only [eS] at hSq
    exact hCast hEqA0 hEqB0 hEqA hEqB (sphereCotensorOverEdge hQid_base k) _ _ hSq
  rw [canonicalSphereHomotopyGroupTotalMap_eq_of_unique hX piY piY hQid_base hQid_lim0 hQid_lim1
    ψId hψ_spec]
  have hsrc_edge :
      (((arrowSliceEdge (Edge.id y) (cSlice.app (op ⦋0⦌) piY.t)).ofEq
          (congrArg ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌)) h0_t)
          (congrArg ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌)) h1_t)).map
        (ArrowsOver.source (Edge.id y))).edge =
      (Edge.id ((simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) piY.t)).edge := by
    have h1 := arrowSliceEdge_map_source (Edge.id y) (cSlice.app (op ⦋0⦌) piY.t)
    rw [hcSlice_proj, constArrowMap_vertex] at h1
    refine h1.trans ?_
    rw [arrowVertexEdge_edge_eq, arrowVertexOfEdge_eq]
    let v := (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) piY.t
    have h2 : arrowVertexEquiv X
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)
          (curry' (SSet.yonedaEquiv.symm (Edge.id v).edge))) =
        SSet.yonedaEquiv.symm (Edge.id v).edge := by
      dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [Equiv.symm_apply_apply]
      exact uncurry'_curry' _
    rw [h2, Equiv.apply_symm_apply]
  have hEqId {a b c : X _⦋0⦌} (ha : a = c) (hb : b = c) {f : Edge a b}
      (hf : f.edge = (Edge.id c).edge) :
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk f ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = 𝟙 (HomotopyCategory.mk c) := by
    subst ha hb
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    rw [Edge.ext hf, HomotopyCategory.homMk_id]
  have hS : (ArrowsOver.source (Edge.id y)).app (op ⦋0⦌)
      ((ArrowsOver.ofSource (Edge.id y)).app (op ⦋0⦌) piY.t) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) piY.t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofSource_source (Edge.id y)) (op ⦋0⦌))
      piY.t
  have hT : (ArrowsOver.source (Edge.id y)).app (op ⦋0⦌)
      ((ArrowsOver.ofTarget (Edge.id y)).app (op ⦋0⦌) piY.t) =
      (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌) piY.t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ArrowsOver.ofTarget_source (Edge.id y)) (op ⦋0⦌))
      piY.t
  exact hEqId hS hT hsrc_edge

/-- For the identity edge `Edge.id y` and any pointwise-limit arrow cone `Q` over it,
`canonicalSphereHomotopyGroupTotalMap` on `(piY, piY)` is the identity morphism in `hX`. -/
theorem canonicalSphereHomotopyGroupTotalMap_id
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y : X _⦋0⦌}
    (piY : SphereHomotopyGroupData hX m y)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge (Edge.id y)))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX piY piY hQ hlim₀ hlim₁ = 𝟙 _ := by
  have hQid_base : simplicialJoinInr _ _ ≫ (piY.q ≫ constArrowMap X) =
      SSet.const (arrowVertexOfEdge (Edge.id y)) := by
    rw [← Category.assoc, piY.hq, SSet.const_comp, constArrowMap_vertex]
  have hQid_0 : (piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 0 = piY.q := by
    rw [Category.assoc, constArrowMap_eval X 0, Category.comp_id]
  have hQid_1 : (piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 1 = piY.q := by
    rw [Category.assoc, constArrowMap_eval X 1, Category.comp_id]
  have hQid_lim0 : IsLimitDiagram ((piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 0) :=
    hQid_0.symm ▸ piY.hlim
  have hQid_lim1 : IsLimitDiagram ((piY.q ≫ constArrowMap X) ≫ arrowEndpoint X 1) :=
    hQid_1.symm ▸ piY.hlim
  rw [canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piY piY hQ hlim₀ hlim₁
    hQid_base hQid_lim0 hQid_lim1]
  exact canonicalSphereHomotopyGroupTotalMap_id_constArrow hX piY hQid_base hQid_lim0 hQid_lim1

omit [X.Quasicategory] in
/-- Helper: precomposition with a `1`-simplex `f : Edge p p'` on `Fun(Z, X)` followed by
`arrowEndpoint X i` equals `evalAtVertex p X` (`i = 0`) or `evalAtVertex p' X` (`i = 1`). -/
private theorem pre_edge_comp_arrowEndpoint {Z : SSet.{u + 1}} {p p' : Z _⦋0⦌} (f : Edge p p')
    (i : Fin 2) :
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X ≫ arrowEndpoint X i =
      evalAtVertex (![p, p'] i) X := by
  have harrow_eval : arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) X := by
    have h1 : evalAtVertex (stdSimplex.obj₀Equiv.symm i) X =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          (ihom.ev (Δ[1] : SSet.{u + 1})).app X := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj X))
    rw [h1, LeanFormalizations.Quasicategories.arrowEndpoint]; rfl
  have hf_app : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
      ![p, p'] i := by
    have key {y : Z _⦋0⦌} (h : SSet.const (stdSimplex.obj₀Equiv.symm i) ≫
        SSet.yonedaEquiv.symm f.edge = SSet.yonedaEquiv.symm y) :
        (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = y := by
      rw [SSet.const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    match i with
    | 0 => exact key (stdSimplex.δ_one_eq_const ▸ f.δ_one_yonedaEquiv_symm)
    | 1 => exact key (stdSimplex.δ_zero_eq_const ▸ f.δ_zero_yonedaEquiv_symm)
  rw [harrow_eval, comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 ((ihom Z).obj X)) ≫
      (SSet.yonedaEquiv.symm f.edge ▷ (ihom Z).obj X) =
      lift (SSet.const (![p, p'] i)) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, SSet.const_comp, hf_app, lift_fst]
    · simp
  rw [hpt, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

omit [X.Quasicategory] in
/-- Helper: evaluating `pre (yonedaEquiv.symm f.edge)` on a vertex `v : Fun(Z, X)₀` produces
`arrowVertexOfEdge (f.map ((functionSpaceVertexEquiv Z X).symm v))`. -/
private theorem pre_edge_app_eq_arrowVertexOfEdge {Z : SSet.{u + 1}} {p p' : Z _⦋0⦌}
    (f : Edge p p') (v : ((ihom Z).obj X) _⦋0⦌) :
    ((MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X).app (op ⦋0⦌) v =
      arrowVertexOfEdge (f.map ((functionSpaceVertexEquiv Z X).symm v)) := by
  let F := (functionSpaceVertexEquiv Z X).symm v
  have hv : v = functionSpaceVertexEquiv Z X F := (Equiv.apply_symm_apply _ _).symm
  rw [hv, SSet.functionSpaceVertexEquiv_pre]
  have hcomp : SSet.yonedaEquiv.symm f.edge ≫ F = SSet.yonedaEquiv.symm (f.map F).edge := by
    rw [Edge.map_edge, SSet.yonedaEquiv_symm_comp]
  rw [hcomp, functionSpaceVertexEquiv_eq_arrowVertexOfEdge, Equiv.symm_apply_apply]

/-- Transport `SphereHomotopyGroupData` along an equality of base vertices `y₁ = y₂`. -/
def castSphereHomotopyGroupData {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {y₁ y₂ : X _⦋0⦌} (hy : y₁ = y₂) (pi : SphereHomotopyGroupData hX m y₁) :
    SphereHomotopyGroupData hX m y₂ := hy ▸ pi

private theorem castSphereHomotopyGroupData_proj {hX : IsInfinityTopos.{u, u + 1} X} {m : ℕ}
    {y₁ y₂ : X _⦋0⦌} (hy : y₁ = y₂) (pi : SphereHomotopyGroupData hX m y₁) :
    (simplicialOvercategoryProjection (SSet.const y₂)).app (op ⦋0⦌)
        (castSphereHomotopyGroupData hy pi).t =
      (simplicialOvercategoryProjection (SSet.const y₁)).app (op ⦋0⦌) pi.t := by
  subst hy; rfl

private theorem canonicalSphereHomotopyGroupTotalMap_castBase
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y₁ y₂ z₁ z₂ : X _⦋0⦌}
    (hy : y₁ = y₂) (hz : z₁ = z₂)
    (piY : SphereHomotopyGroupData hX m y₁) (piZ : SphereHomotopyGroupData hX m z₁)
    {e : Edge y₁ z₁}
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hQ' : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge (e.ofEq hy hz)))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint X 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX (castSphereHomotopyGroupData hy piY)
        (castSphereHomotopyGroupData hz piZ) hQ' hlim₀ hlim₁ =
      eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hy piY)) ≫
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ ≫
      eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hz piZ).symm) := by
  subst hy hz
  change canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ' hlim₀ hlim₁ =
    eqToHom (rfl : _ = _) ≫ canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ ≫
      eqToHom (rfl : _ = _)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option maxHeartbeats 2000000 in
/-- **Master family evaluation formula:** given a family of sphere cotensor truncations
`τ : cotensorEvaluation q k ⟶ t` over a diagram `g : Z ⟶ X` (with pointwise `0`-truncations at
`p, p' : Z₀`), restricting along an edge `f : Edge p p'` computes
`canonicalSphereHomotopyGroupTotalMap` on `(piY, piZ)` by conjugating `(proj t)(f)` with the
`truncationComparisonIso`s at `p` and `p'`. -/
theorem family_eval_totalMap (hX : IsInfinityTopos.{u, u + 1} X)
    {Z : SSet.{u + 1}} [Z.Quasicategory] {m : ℕ}
    {g : ((ihom Z).obj X) _⦋0⦌}
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ (ihom Z).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const g)
    {t : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X)) _⦋0⦌}
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    {p p' : Z _⦋0⦌} (f : Edge p p')
    (hlim_p : IsLimitDiagram (q ≫ evalAtVertex p X))
    (hlim_p' : IsLimitDiagram (q ≫ evalAtVertex p' X))
    (hq_p : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex p X =
      SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g))
    (hq_p' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex p' X =
      SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (hloc_p : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p τ hq_p).edge))
    (hloc_p' : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p' τ hq_p').edge))
    (piY : SphereHomotopyGroupData hX m ((evalAtVertex p X).app (op ⦋0⦌) g))
    (piZ : SphereHomotopyGroupData hX m ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (e_f : Edge ((evalAtVertex p X).app (op ⦋0⦌) g) ((evalAtVertex p' X).app (op ⦋0⦌) g))
    (he_f : e_f.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge)
    (hQ_f : simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X =
      SSet.const (arrowVertexOfEdge e_f))
    (hlim_f0 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 0))
    (hlim_f1 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 1)) :
    letI : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    letI : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    let Ft : Z ⟶ X := (functionSpaceVertexEquiv Z X).symm
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)
    have hy_t : Ft.app (op ⦋0⦌) p =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g))).app
          (op ⦋0⦌) (sliceValueAt p t) := by
      dsimp only [Ft, sliceValueAt]
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p X) g) (op ⦋0⦌)) t).symm
    have hz_t : Ft.app (op ⦋0⦌) p' =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))).app
          (op ⦋0⦌) (sliceValueAt p' t) := by
      dsimp only [Ft, sliceValueAt]
      rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) g) (op ⦋0⦌)) t).symm
    let φ_p := truncationComparisonIso hq_p hlim_p piY.hq piY.hlim (boundaryLastVertex (m + 1))
      (cotensorEdgeAt p τ hq_p) piY.τ hloc_p piY.hτ
    let φ_p' := truncationComparisonIso hq_p' hlim_p' piZ.hq piZ.hlim (boundaryLastVertex (m + 1))
      (cotensorEdgeAt p' τ hq_p') piZ.τ hloc_p' piZ.hτ
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ_f hlim_f0 hlim_f1 =
      homotopyCategoryMap (simplicialOvercategoryProjection _) φ_p.inv ≫
      eqToHom (congrArg HomotopyCategory.mk hy_t.symm) ≫
      homMk (f.map Ft) ≫
      eqToHom (congrArg HomotopyCategory.mk hz_t) ≫
      homotopyCategoryMap (simplicialOvercategoryProjection _) φ_p'.hom := by
  intro Ft hy_t hz_t φ_p φ_p'
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let pre_f : (ihom Z).obj X ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X :=
    (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X
  have hpre_g : pre_f.app (op ⦋0⦌) g = arrowVertexOfEdge e_f := by
    rw [pre_edge_app_eq_arrowVertexOfEdge]
    rw [arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he_f]
  let eqP := eqToIso (congrArg (fun v ↦ simplicialOvercategory
    (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X)) hpre_g)
  let pSlice : simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj X) ⟶
      arrowSlice e_f :=
    pointSliceMap pre_f g ≫ eqP.hom
  have hpSlice_zero : pSlice ≫ arrowSliceZero e_f = pointSliceMap (evalAtVertex p X) g := by
    refine (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 0) g hpre_g
      (arrowVertexOfEdge_endpoint_zero e_f) (evalAtVertex p X)
      (pre_edge_comp_arrowEndpoint f 0) rfl).trans ?_
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  have hpSlice_one : pSlice ≫ arrowSliceOne e_f = pointSliceMap (evalAtVertex p' X) g := by
    refine (pointSliceMap_comp_eqToIso_comp pre_f (arrowEndpoint X 1) g hpre_g
      (arrowVertexOfEdge_endpoint_one e_f) (evalAtVertex p' X)
      (pre_edge_comp_arrowEndpoint f 1) rfl).trans ?_
    simp only [eqToIso_refl, Iso.refl_hom, Category.comp_id]
  let k := boundaryLastVertex (m + 1)
  have hpSlice_cot : pSlice.app (op ⦋0⦌) (cotensorEvaluation q hq k) =
      cotensorEvaluation (q ≫ pre_f) hQ_f k := by
    have h1 : (pointSliceMap pre_f g).app (op ⦋0⦌) (cotensorEvaluation q hq k) =
        cotensorEvaluation (q ≫ pre_f) (by rw [← Category.assoc, hq, SSet.const_comp]) k :=
      pointSliceMap_cotensorEvaluation pre_f hq _ k
    change eqP.hom.app (op ⦋0⦌) ((pointSliceMap pre_f g).app (op ⦋0⦌) _) = _
    rw [h1]
    exact eqToIso_slice_cotensorEvaluation hpre_g _ hQ_f k
  have hpSlice_proj (v : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌) :
      (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e_f))).app (op ⦋0⦌)
        (pSlice.app (op ⦋0⦌) v) =
      pre_f.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) v) := by
    have key {v₁ v₂ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hv : v₁ = v₂)
        (w : (simplicialOvercategory (SSet.const v₁ : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌) :
        (simplicialOvercategoryProjection (SSet.const v₂)).app (op ⦋0⦌)
          ((eqToIso (congrArg (fun v ↦ simplicialOvercategory (SSet.const v : (Δ[0] : SSet.{u + 1}) ⟶ _))
            hv)).hom.app (op ⦋0⦌) w) =
        (simplicialOvercategoryProjection (SSet.const v₁)).app (op ⦋0⦌) w := by
      subst hv; rfl
    change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (eqP.hom.app (op ⦋0⦌) ((pointSliceMap pre_f g).app (op ⦋0⦌) v)) = _
    rw [key hpre_g]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (pointSliceMap_projection pre_f g) (op ⦋0⦌)) v
  let τArr : Edge (cotensorEvaluation (q ≫ pre_f) hQ_f k) (pSlice.app (op ⦋0⦌) t) :=
    (τ.map pSlice).ofEq hpSlice_cot rfl
  have hnat := arrowSliceEdge_naturality e_f τArr
  have h0_t : (arrowSliceZero e_f).app (op ⦋0⦌) (pSlice.app (op ⦋0⦌) t) = sliceValueAt p t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpSlice_zero (op ⦋0⦌)) t
  have h1_t : (arrowSliceOne e_f).app (op ⦋0⦌) (pSlice.app (op ⦋0⦌) t) = sliceValueAt p' t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hpSlice_one (op ⦋0⦌)) t
  have h0_cot : (arrowSliceZero e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k) =
      cotensorEvaluation (q ≫ evalAtVertex p X) hq_p k := by
    rw [← hpSlice_cot]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hpSlice_zero (op ⦋0⦌)) _).trans
      (pointSliceMap_cotensorEvaluation (evalAtVertex p X) hq hq_p k)
  have h1_cot : (arrowSliceOne e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k) =
      cotensorEvaluation (q ≫ evalAtVertex p' X) hq_p' k := by
    rw [← hpSlice_cot]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hpSlice_one (op ⦋0⦌)) _).trans
      (pointSliceMap_cotensorEvaluation (evalAtVertex p' X) hq hq_p' k)
  let e_t : Edge ((ArrowsOver.ofSource e_f).app (op ⦋0⦌) (sliceValueAt p t))
      ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌) (sliceValueAt p' t)) :=
    (arrowSliceEdge e_f (pSlice.app (op ⦋0⦌) t)).ofEq
      (congrArg ((ArrowsOver.ofSource e_f).app (op ⦋0⦌)) h0_t)
      (congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌)) h1_t)
  let ψCand : HomotopyCategory.mk ((ArrowsOver.ofSource e_f).app (op ⦋0⦌) piY.t) ⟶
      HomotopyCategory.mk ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌) piZ.t) :=
    homotopyCategoryMap (ArrowsOver.ofSource e_f) φ_p.inv ≫
      homMk e_t ≫
      homotopyCategoryMap (ArrowsOver.ofTarget e_f) φ_p'.hom
  have hQf0 : (q ≫ pre_f) ≫ arrowEndpoint X 0 = q ≫ evalAtVertex p X := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 0]; rfl
  have hQf1 : (q ≫ pre_f) ≫ arrowEndpoint X 1 = q ≫ evalAtVertex p' X := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 1]; rfl
  have hIsoEq {a : X _⦋0⦌}
      {r₁ r₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X}
      (hr : r₁ = r₂) (hr₁ : simplicialJoinInr _ _ ≫ r₁ = SSet.const a) (hl₁ : IsLimitDiagram r₁)
      (hr₂ : simplicialJoinInr _ _ ≫ r₂ = SSet.const a) (hl₂ : IsLimitDiagram r₂)
      (hv : cotensorEvaluation r₁ hr₁ k = cotensorEvaluation r₂ hr₂ k) :
      letI : (simplicialOvercategory (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (cotensorComparisonIso hr₁ hl₁ hr₂ hl₂ k).hom =
        eqToHom (congrArg HomotopyCategory.mk hv) := by
    subst hr
    let : (simplicialOvercategory (SSet.const a : (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have t := ((SimplicialMap.isHFinal_iff_isFinal _).2
      (isFinal_coneSliceVertex hl₂ hr₂)).isTerminal_homotopyCategory.some
    have hid : (limitConeIso hr₁ hl₁ hr₂ hl₂).hom = 𝟙 _ := t.hom_ext _ _
    dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    rw [hid, show homotopyCategoryMap _ (𝟙 _) = 𝟙 _ from CategoryTheory.Functor.map_id _ _]; simp
  have h0_eq : cotensorEvaluation ((q ≫ pre_f) ≫ arrowEndpoint X 0)
      (sphereCotensorArrowCone_base_zero hQ_f) k =
      cotensorEvaluation (q ≫ evalAtVertex p X) hq_p k :=
    (arrowSliceZero_cotensorEvaluation hQ_f k).symm.trans h0_cot
  have h1_eq : cotensorEvaluation ((q ≫ pre_f) ≫ arrowEndpoint X 1)
      (sphereCotensorArrowCone_base_one hQ_f) k =
      cotensorEvaluation (q ≫ evalAtVertex p' X) hq_p' k :=
    (arrowSliceOne_cotensorEvaluation hQ_f k).symm.trans h1_cot
  have hτ_p : homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0) ≫
      φ_p.inv = eqToHom (congrArg HomotopyCategory.mk h0_eq) ≫ homMk (cotensorEdgeAt p τ hq_p) := by
    have h0_comp : (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0
        hq_p hlim_p k).hom ≫
        (cotensorComparisonIso hq_p hlim_p piY.hq piY.hlim k).hom =
      (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0
        piY.hq piY.hlim k).hom := by
      let : (simplicialOvercategory (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g) :
          (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
      have t₃ := ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_coneSliceVertex piY.hlim piY.hq)).isTerminal_homotopyCategory.some
      have hcomp := t₃.hom_ext
        ((limitConeIso (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0 hq_p hlim_p).hom ≫
          (limitConeIso hq_p hlim_p piY.hq piY.hlim).hom)
        (limitConeIso (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0 piY.hq piY.hlim).hom
      dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homotopyCategoryMap _ _), ← homotopyCategoryMap_comp, hcomp]
    have h0_iso : (cotensorComparisonIso (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0
        hq_p hlim_p k).hom = eqToHom (congrArg HomotopyCategory.mk h0_eq) :=
      hIsoEq hQf0 (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0 hq_p hlim_p h0_eq
    rw [h0_iso] at h0_comp
    rw [piY.homMk_transportedTruncation, ← h0_comp,
      Category.assoc (eqToHom (congrArg HomotopyCategory.mk h0_eq)),
      Category.assoc (eqToHom (congrArg HomotopyCategory.mk h0_eq))]
    exact congrArg (eqToHom (congrArg HomotopyCategory.mk h0_eq) ≫ ·) (by
      dsimp only [φ_p]
      rw [← homMk_comp_truncationComparisonIso hq_p hlim_p piY.hq piY.hlim k
        (cotensorEdgeAt p τ hq_p) piY.τ hloc_p piY.hτ,
        Category.assoc, Iso.hom_inv_id, Category.comp_id])
  have hτ_p' : homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ_f) hlim_f1) =
      eqToHom (congrArg HomotopyCategory.mk h1_eq) ≫ homMk (cotensorEdgeAt p' τ hq_p') ≫
        φ_p'.hom := by
    have h1_comp : (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_f) hlim_f1
        hq_p' hlim_p' k).hom ≫
        (cotensorComparisonIso hq_p' hlim_p' piZ.hq piZ.hlim k).hom =
      (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_f) hlim_f1
        piZ.hq piZ.hlim k).hom := by
      let : (simplicialOvercategory (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g) :
          (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
      have t₃ := ((SimplicialMap.isHFinal_iff_isFinal _).2
        (isFinal_coneSliceVertex piZ.hlim piZ.hq)).isTerminal_homotopyCategory.some
      have hcomp := t₃.hom_ext
        ((limitConeIso (sphereCotensorArrowCone_base_one hQ_f) hlim_f1 hq_p' hlim_p').hom ≫
          (limitConeIso hq_p' hlim_p' piZ.hq piZ.hlim).hom)
        (limitConeIso (sphereCotensorArrowCone_base_one hQ_f) hlim_f1 piZ.hq piZ.hlim).hom
      dsimp only [cotensorComparisonIso, homotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (homotopyCategoryMap _ _), ← homotopyCategoryMap_comp, hcomp]
    have h1_iso : (cotensorComparisonIso (sphereCotensorArrowCone_base_one hQ_f) hlim_f1
        hq_p' hlim_p' k).hom = eqToHom (congrArg HomotopyCategory.mk h1_eq) :=
      hIsoEq hQf1 (sphereCotensorArrowCone_base_one hQ_f) hlim_f1 hq_p' hlim_p' h1_eq
    rw [h1_iso] at h1_comp
    rw [piZ.homMk_transportedTruncation, ← h1_comp,
      Category.assoc (eqToHom (congrArg HomotopyCategory.mk h1_eq))]
    exact congrArg (eqToHom (congrArg HomotopyCategory.mk h1_eq) ≫ ·)
      (homMk_comp_truncationComparisonIso hq_p' hlim_p' piZ.hq piZ.hlim k
        (cotensorEdgeAt p' τ hq_p') piZ.τ hloc_p' piZ.hτ).symm
  have hψ_spec :
      homotopyCategoryMap (ArrowsOver.ofSource e_f)
          (homMk (piY.transportedTruncation (sphereCotensorArrowCone_base_zero hQ_f) hlim_f0)) ≫
        ψCand =
      homMk (sphereCotensorOverEdge hQ_f (boundaryLastVertex (m + 1))) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e_f)
          (homMk (piZ.transportedTruncation (sphereCotensorArrowCone_base_one hQ_f) hlim_f1)) := by
    dsimp only [ψCand]
    rw [← Category.assoc (homotopyCategoryMap (ArrowsOver.ofSource e_f) _),
      ← homotopyCategoryMap_comp, hτ_p, hτ_p',
      homotopyCategoryMap_comp, homotopyCategoryMap_comp, homotopyCategoryMap_comp]
    rw [homotopyCategoryMap_eqToHom (ArrowsOver.ofSource e_f) h0_eq,
      homotopyCategoryMap_eqToHom (ArrowsOver.ofTarget e_f) h1_eq]
    simp only [Category.assoc]
    have hτ0 : ((τArr.map (arrowSliceZero e_f)).map (ArrowsOver.ofSource e_f)).edge =
        ((cotensorEdgeAt p τ hq_p).map (ArrowsOver.ofSource e_f)).edge := by
      have h1 : (τArr.map (arrowSliceZero e_f)).edge = (cotensorEdgeAt p τ hq_p).edge := by
        change ((pSlice ≫ arrowSliceZero e_f).app (op ⦋1⦌)) τ.edge = _
        rw [hpSlice_zero]; rfl
      exact congrArg ((ArrowsOver.ofSource e_f).app (op ⦋1⦌)) h1
    have hτ1 : ((τArr.map (arrowSliceOne e_f)).map (ArrowsOver.ofTarget e_f)).edge =
        ((cotensorEdgeAt p' τ hq_p').map (ArrowsOver.ofTarget e_f)).edge := by
      have h1 : (τArr.map (arrowSliceOne e_f)).edge = (cotensorEdgeAt p' τ hq_p').edge := by
        change ((pSlice ≫ arrowSliceOne e_f).app (op ⦋1⦌)) τ.edge = _
        rw [hpSlice_one]; rfl
      exact congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋1⦌)) h1
    have hSq : eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOver.ofSource e_f).app (op ⦋0⦌) v)) h0_eq) ≫
        homotopyCategoryMap (ArrowsOver.ofSource e_f) (homMk (cotensorEdgeAt p τ hq_p)) ≫
        homMk e_t =
        homMk (sphereCotensorOverEdge hQ_f k) ≫
        eqToHom (congrArg (fun v ↦ HomotopyCategory.mk ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌) v)) h1_eq) ≫
        homotopyCategoryMap (ArrowsOver.ofTarget e_f) (homMk (cotensorEdgeAt p' τ hq_p')) := by
      have hEqA : (ArrowsOver.ofSource e_f).app (op ⦋0⦌)
          ((arrowSliceZero e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k)) =
          (ArrowsOver.ofSource e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ evalAtVertex p X) hq_p k) :=
        congrArg ((ArrowsOver.ofSource e_f).app (op ⦋0⦌)) h0_cot
      have hEqB : (ArrowsOver.ofTarget e_f).app (op ⦋0⦌)
          ((arrowSliceOne e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k)) =
          (ArrowsOver.ofTarget e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ evalAtVertex p' X) hq_p' k) :=
        congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌)) h1_cot
      have hEqA0 : (ArrowsOver.ofSource e_f).app (op ⦋0⦌)
          (cotensorEvaluation ((q ≫ pre_f) ≫ arrowEndpoint X 0)
            (sphereCotensorArrowCone_base_zero hQ_f) k) =
          (ArrowsOver.ofSource e_f).app (op ⦋0⦌)
            ((arrowSliceZero e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k)) :=
        congrArg ((ArrowsOver.ofSource e_f).app (op ⦋0⦌))
          (arrowSliceZero_cotensorEvaluation hQ_f k).symm
      have hEqB0 : (ArrowsOver.ofTarget e_f).app (op ⦋0⦌)
          (cotensorEvaluation ((q ≫ pre_f) ≫ arrowEndpoint X 1)
            (sphereCotensorArrowCone_base_one hQ_f) k) =
          (ArrowsOver.ofTarget e_f).app (op ⦋0⦌)
            ((arrowSliceOne e_f).app (op ⦋0⦌) (cotensorEvaluation (q ≫ pre_f) hQ_f k)) :=
        congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌))
          (arrowSliceOne_cotensorEvaluation hQ_f k).symm
      let eS := (sphereCotensorOverEdge hQ_f k).ofEq hEqA0 hEqB0
      have hSq' : eqToHom (congrArg HomotopyCategory.mk hEqA) ≫
          homotopyCategoryMap (ArrowsOver.ofSource e_f) (homMk (cotensorEdgeAt p τ hq_p)) ≫
          homMk e_t =
          homMk eS ≫ eqToHom (congrArg HomotopyCategory.mk hEqB) ≫
          homotopyCategoryMap (ArrowsOver.ofTarget e_f) (homMk (cotensorEdgeAt p' τ hq_p')) := by
        rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
        dsimp only [e_t]
        exact homMk_square_transport hEqA hEqB
          (congrArg ((ArrowsOver.ofSource e_f).app (op ⦋0⦌)) h0_t)
          (congrArg ((ArrowsOver.ofTarget e_f).app (op ⦋0⦌)) h1_t)
          (arrowSliceEdge_cotensorEvaluation hQ_f k) hτ1 hτ0 rfl hnat
      have hCast {a₁ a₂ b₁ b₂ c d e' : (ArrowsOver e_f) _⦋0⦌}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (ha' : a₂ = c) (hb' : b₂ = d)
          (f0 : Edge a₁ b₁) (u : HomotopyCategory.mk c ⟶ HomotopyCategory.mk e')
          (v : HomotopyCategory.mk d ⟶ HomotopyCategory.mk e')
          (h : eqToHom (congrArg HomotopyCategory.mk ha') ≫ u =
            homMk (f0.ofEq ha hb) ≫ eqToHom (congrArg HomotopyCategory.mk hb') ≫ v) :
          eqToHom (congrArg HomotopyCategory.mk (ha.trans ha')) ≫ u =
            homMk f0 ≫ eqToHom (congrArg HomotopyCategory.mk (hb.trans hb')) ≫ v := by
        subst ha hb
        rw [show f0.ofEq rfl rfl = f0 from Edge.ext rfl] at h
        exact h
      dsimp only [eS] at hSq'
      exact hCast hEqA0 hEqB0 hEqA hEqB (sphereCotensorOverEdge hQ_f k) _ _ hSq'
    rw [← Category.assoc (eqToHom _), ← Category.assoc (eqToHom _ ≫ _), Category.assoc (eqToHom _),
      hSq]
    simp only [Category.assoc]
    rfl
  rw [canonicalSphereHomotopyGroupTotalMap_eq_of_unique hX piY piZ hQ_f hlim_f0 hlim_f1
    ψCand hψ_spec]
  dsimp only [ψCand]
  rw [homotopyCategoryMap_comp, homotopyCategoryMap_comp]
  have hSrcZero : ArrowsOver.ofSource e_f ≫ ArrowsOver.source e_f =
      simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g)) :=
    ArrowsOver.ofSource_source e_f
  have hSrcOne : ArrowsOver.ofTarget e_f ≫ ArrowsOver.source e_f =
      simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g)) :=
    ArrowsOver.ofTarget_source e_f
  have hFuncEq {A : SSet.{u + 1}} [A.Quasicategory] {F₁ F₂ : A ⟶ X} (hF : F₁ = F₂)
      {a b : A _⦋0⦌} (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      eqToHom (congrArg (fun F : A ⟶ X ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) a)) hF.symm) ≫
        homotopyCategoryMap F₁ u =
      homotopyCategoryMap F₂ u ≫
        eqToHom (congrArg (fun F : A ⟶ X ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) b)) hF.symm) := by
    subst hF; simp
  have hLeft := hFuncEq hSrcZero φ_p.inv
  have hRight := hFuncEq hSrcOne.symm φ_p'.hom
  have hEdgeFt : (e_t.map (ArrowsOver.source e_f)).edge = (f.map Ft).edge := by
    have h1 := arrowSliceEdge_map_source e_f (pSlice.app (op ⦋0⦌) t)
    rw [hpSlice_proj, pre_edge_app_eq_arrowVertexOfEdge] at h1
    refine h1.trans ?_
    rw [arrowVertexEdge_edge_eq, arrowVertexOfEdge_eq]
    have h2 : arrowVertexEquiv X
        (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj X)
          (curry' (SSet.yonedaEquiv.symm (f.map Ft).edge))) =
        SSet.yonedaEquiv.symm (f.map Ft).edge := by
      dsimp only [arrowVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
      rw [Equiv.symm_apply_apply]
      exact uncurry'_curry' _
    rw [h2, Equiv.apply_symm_apply]
  have hMid :
      eqToHom (congrArg (fun F : _ ⟶ X ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) (sliceValueAt p t)))
        hSrcZero.symm) ≫
      homMk (e_t.map (ArrowsOver.source e_f)) ≫
      eqToHom (congrArg (fun F : _ ⟶ X ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) (sliceValueAt p' t)))
        hSrcOne) =
      eqToHom (congrArg HomotopyCategory.mk hy_t.symm) ≫
      homMk (f.map Ft) ≫
      eqToHom (congrArg HomotopyCategory.mk hz_t) := by
    have key {a₁ a₂ b₁ b₂ c₁ c₂ : X _⦋0⦌} (ha : a₁ = c₁) (ha' : a₂ = c₁)
        (hb : b₁ = c₂) (hb' : b₂ = c₂) {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂}
        (he : e₁.edge = e₂.edge) :
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hb) =
        eqToHom (congrArg HomotopyCategory.mk ha'.symm) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb') := by
      subst ha ha' hb hb'
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
    exact key
      (congrArg (fun F : _ ⟶ X ↦ F.app (op ⦋0⦌) (sliceValueAt p t)) hSrcZero) hy_t
      (congrArg (fun F : _ ⟶ X ↦ F.app (op ⦋0⦌) (sliceValueAt p' t)) hSrcOne) hz_t hEdgeFt
  have hMapComp {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
      (F₁ : A ⟶ B) (F₂ : B ⟶ X) {a b : A _⦋0⦌} (u : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
      homotopyCategoryMap F₂ (homotopyCategoryMap F₁ u) = homotopyCategoryMap (F₁ ≫ F₂) u := by
    obtain ⟨e, rfl⟩ : ∃ e : Edge a b, homMk e = u := exists_edge_of_homotopyCategory_hom u
    rw [homotopyCategoryMap_homMk, homotopyCategoryMap_homMk, homotopyCategoryMap_homMk]
    rfl
  rw [hMapComp (ArrowsOver.ofSource e_f) (ArrowsOver.source e_f),
    hMapComp (ArrowsOver.ofTarget e_f) (ArrowsOver.source e_f)]
  simp only [Category.assoc]
  rw [← Category.assoc (eqToHom _), hLeft, Category.assoc]
  congr 1
  rw [homotopyCategoryMap_homMk, ← hRight, ← Category.assoc (eqToHom _),
    ← Category.assoc (eqToHom _ ≫ _), Category.assoc (eqToHom _), hMid, Category.assoc,
    Category.assoc]

set_option maxHeartbeats 400000 in
/-- **Unconditional homotopy invariance of `canonicalSphereHomotopyGroupTotalMap` in `hX`:**
if `e₁, e₂ : Edge y z` represent the same morphism in `hX`, then
`canonicalSphereHomotopyGroupTotalMap` on `(piY, piZ)` agrees for any pointwise-limit arrow cones
`Q₁` over `e₁` and `Q₂` over `e₂`. -/
theorem canonicalSphereHomotopyGroupTotalMap_eq_of_homMk_eq
    (hX : IsInfinityTopos.{u, u + 1} X) {m : ℕ} {y z : X _⦋0⦌}
    {e₁ e₂ : Edge y z} (he : homMk e₁ = homMk e₂)
    (piY : SphereHomotopyGroupData hX m y) (piZ : SphereHomotopyGroupData hX m z)
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint X 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj X}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint X 1)) :
    canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₁ hlim₁₀ hlim₁₁ =
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ₂ hlim₂₀ hlim₂₁ := by
  have hcomp : homMk (Edge.id y) ≫ homMk e₁ = homMk e₂ := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, he]
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm c.simplex
  let g : ((ihom (Δ[2] : SSet.{u + 1})).obj X) _⦋0⦌ :=
    functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X σ
  have : (Δ[2] : SSet.{u + 1}).Quasicategory := inferInstance
  let k := boundaryLastVertex (m + 1)
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily (m + 1) k g
  obtain ⟨q, κ, hκ, hlim_q, τ, -, hτ_conn, ht_trunc⟩ := hb
  have hq : simplicialJoinInr _ _ ≫ q = SSet.const g := hκ.inr_comp_target
  have hlim_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) : IsLimitDiagram (q ≫ evalAtVertex a X) := by
    have hEx : ∀ v : (Δ[2] : SSet.{u + 1}) _⦋0⦌,
        ∃ c' : simplicialLeftCone (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶ X,
          simplicialLeftConeDiagram.app _ ≫ c' =
            (simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v X ∧
          IsLimitDiagram c' := fun v ↦
      hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[m + 1 + 1] : SSet.{u + 1})
        ((simplicialLeftConeDiagram.app _ ≫ q) ≫ evalAtVertex v X)
    exact (isLimitDiagram_functor_iff q hEx).1 hlim_q a
  have hq_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
      simplicialJoinInr _ _ ≫ q ≫ evalAtVertex a X =
        SSet.const ((evalAtVertex a X).app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hloc_pt (a : (Δ[2] : SSet.{u + 1}) _⦋0⦌) :
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt a τ (hq_pt a)).edge) := by
    let F := evalAtVertex a X
    let : (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    have hσ₁ : IsNConnective (connectivityDegreeOfInt (0 + 1))
        ((cotensorEdgeAt a τ (hq_pt a)).map (simplicialOvercategoryProjection _)) := by
      refine (isNConnective_iff_of_edge_eq ?_ _).1 (hτ_conn a)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pointSliceMap_projection F g) (op ⦋1⦌))
        τ.edge).symm
    have ht' : IsTruncatedObject 0 (sliceValueAt a t) := by
      dsimp only [sliceValueAt]
      rw [← overcategoryVertex_overVertexEdgeStruct g t, pointSliceMap_overcategoryVertex]
      exact (isTruncatedMorphism_iff_isTruncatedObject_overcategory 0 _).1 (ht_trunc a)
    exact (isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ _).2
      ⟨ht', fun _ hz ↦ hX.connectivityAmbient.isIso_nativePrecomposition_overcategory _ hσ₁ hz⟩
  let v0 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let v1 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 1
  let v2 : (Δ[2] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 2
  have hσ_face (j : Fin 3) : SSet.yonedaEquiv (stdSimplex.δ j ≫ σ) = X.δ j c.simplex := by
    dsimp only [σ]
    exact (stdSimplex.yonedaEquiv_δ_comp (SSet.yonedaEquiv.symm c.simplex) j).trans
      (congrArg (X.δ j) (Equiv.apply_symm_apply _ _))
  have hσ_v0 : (evalAtVertex v0 X).app (op ⦋0⦌) g = y := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id y).edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 2, Equiv.apply_symm_apply, c.d₂]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (2 : Fin 3) = SSet.const v0 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_one_eq_const,
        (Edge.id y).δ_one_yonedaEquiv_symm] :
        (SSet.const v0 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm y)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  have hσ_v1 : (evalAtVertex v1 X).app (op ⦋0⦌) g = y := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm (Edge.id y).edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 2, Equiv.apply_symm_apply, c.d₂]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (2 : Fin 3) = SSet.const v1 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_zero_eq_const,
        (Edge.id y).δ_zero_yonedaEquiv_symm] :
        (SSet.const v1 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm y)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  have hσ_v2 : (evalAtVertex v2 X).app (op ⦋0⦌) g = z := by
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    have h1 : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm e₁.edge := by
      apply SSet.yonedaEquiv.injective; rw [hσ_face 0, Equiv.apply_symm_apply, c.d₀]
    have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫
        stdSimplex.δ (0 : Fin 3) = SSet.const v2 := by
      rw [SSet.const_comp]; rfl
    have h3 := congrArg (fun u : (Δ[0] : SSet.{u + 1}) ⟶ X ↦ SSet.yonedaEquiv u)
      (by rw [← h2, Category.assoc, h1, ← stdSimplex.δ_zero_eq_const,
        e₁.δ_zero_yonedaEquiv_symm] :
        (SSet.const v2 : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫ σ = SSet.yonedaEquiv.symm z)
    rwa [SSet.const_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h3
  let f2 : Edge v0 v1 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let f0 : Edge v1 v2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  let f1 : Edge v0 v2 := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) : (Δ[1] : SSet.{u + 1}) ⟶ Δ[2]))
    (by apply stdSimplex.obj₀Equiv.injective; rfl) (by apply stdSimplex.obj₀Equiv.injective; rfl)
  have hf_comp : homMk f2 ≫ homMk f0 = homMk f1 :=
    HomotopyCategory.homMk_comp_homMk ⟨SSet.yonedaEquiv (𝟙 (Δ[2] : SSet.{u + 1})), rfl, rfl, rfl⟩
  have hEdge_f (j : Fin 3) {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b)
      (hfj : SSet.yonedaEquiv.symm fj.edge = stdSimplex.δ j)
      {u w : X _⦋0⦌} (ej : Edge u w) (hej : X.δ j c.simplex = ej.edge) :
      ej.edge = (fj.map ((functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm g)).edge := by
    rw [Equiv.symm_apply_apply, Edge.map_edge]
    have h1 := hσ_face j
    rw [← hfj, SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply] at h1
    exact hej.symm.trans h1.symm
  have hQ_f {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b)
      {u w : X _⦋0⦌} (ej : Edge u w)
      (he : ej.edge = (fj.map ((functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm g)).edge) :
      simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm fj.edge)).app X =
        SSet.const (arrowVertexOfEdge ej) := by
    rw [← Category.assoc, hq, SSet.const_comp, pre_edge_app_eq_arrowVertexOfEdge,
      arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he]
  have hlim_f {a b : (Δ[2] : SSet.{u + 1}) _⦋0⦌} (fj : Edge a b) (i : Fin 2) :
      IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm fj.edge)).app X) ≫
        arrowEndpoint X i) := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint fj i]
    exact hlim_pt (![a, b] i)
  have he_f2 := hEdge_f 2 f2 (Equiv.symm_apply_apply _ _) (Edge.id y) c.d₂
  have he_f0 := hEdge_f 0 f0 (Equiv.symm_apply_apply _ _) e₁ c.d₀
  have he_f1 := hEdge_f 1 f1 (Equiv.symm_apply_apply _ _) e₂ c.d₁
  let pi0 := castSphereHomotopyGroupData hσ_v0.symm piY
  let pi1 := castSphereHomotopyGroupData hσ_v1.symm piY
  let pi2 := castSphereHomotopyGroupData hσ_v2.symm piZ
  let e2' := (Edge.id y).ofEq hσ_v0.symm hσ_v1.symm
  let e0' := e₁.ofEq hσ_v1.symm hσ_v2.symm
  let e1' := e₂.ofEq hσ_v0.symm hσ_v2.symm
  have hTot2 := family_eval_totalMap hX hq τ f2 (hlim_pt v0) (hlim_pt v1)
    (hq_pt v0) (hq_pt v1) (hloc_pt v0) (hloc_pt v1) pi0 pi1 e2' he_f2
    (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1)
  have hTot0 := family_eval_totalMap hX hq τ f0 (hlim_pt v1) (hlim_pt v2)
    (hq_pt v1) (hq_pt v2) (hloc_pt v1) (hloc_pt v2) pi1 pi2 e0' he_f0
    (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1)
  have hTot1 := family_eval_totalMap hX hq τ f1 (hlim_pt v0) (hlim_pt v2)
    (hq_pt v0) (hq_pt v2) (hloc_pt v0) (hloc_pt v2) pi0 pi2 e1' he_f1
    (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1)
  have hCast2 := canonicalSphereHomotopyGroupTotalMap_castBase hX hσ_v0.symm hσ_v1.symm piY piY
    (hQ_f f2 (Edge.id y) he_f2) (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1)
  have hCast0 := canonicalSphereHomotopyGroupTotalMap_castBase hX hσ_v1.symm hσ_v2.symm piY piZ
    (hQ_f f0 e₁ he_f0) (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1)
  have hCast1 := canonicalSphereHomotopyGroupTotalMap_castBase hX hσ_v0.symm hσ_v2.symm piY piZ
    (hQ_f f1 e₂ he_f1) (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1)
  have hId2 : canonicalSphereHomotopyGroupTotalMap hX piY piY
      (hQ_f f2 (Edge.id y) he_f2) (hlim_f f2 0) (hlim_f f2 1) = 𝟙 _ :=
    canonicalSphereHomotopyGroupTotalMap_id hX piY _ _ _
  have hEq01 :
      canonicalSphereHomotopyGroupTotalMap hX pi0 pi1 (hQ_f f2 e2' he_f2) (hlim_f f2 0) (hlim_f f2 1) ≫
      canonicalSphereHomotopyGroupTotalMap hX pi1 pi2 (hQ_f f0 e0' he_f0) (hlim_f f0 0) (hlim_f f0 1) =
      canonicalSphereHomotopyGroupTotalMap hX pi0 pi2 (hQ_f f1 e1' he_f1) (hlim_f f1 0) (hlim_f f1 1) := by
    rw [hTot2, hTot0, hTot1]
    let Ft : (Δ[2] : SSet.{u + 1}) ⟶ X := (functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) X).symm
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)
    have hFt_comp : homMk (f2.map Ft) ≫ homMk (f0.map Ft) = homMk (f1.map Ft) := by
      have h := congrArg (mapHomotopyCategory Ft).map hf_comp
      rwa [Functor.map_comp] at h
    have hCancel1 :
        homotopyCategoryMap
            (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex v1 X).app (op ⦋0⦌) g)))
            (truncationComparisonIso (hq_pt v1) (hlim_pt v1) pi1.hq pi1.hlim
              (boundaryLastVertex (m + 1)) (cotensorEdgeAt v1 τ (hq_pt v1)) pi1.τ
              (hloc_pt v1) pi1.hτ).hom ≫
          homotopyCategoryMap
            (simplicialOvercategoryProjection
              (SSet.const ((evalAtVertex v1 X).app (op ⦋0⦌) g)))
            (truncationComparisonIso (hq_pt v1) (hlim_pt v1) pi1.hq pi1.hlim
              (boundaryLastVertex (m + 1)) (cotensorEdgeAt v1 τ (hq_pt v1)) pi1.τ
              (hloc_pt v1) pi1.hτ).inv = 𝟙 _ := by
      rw [← homotopyCategoryMap_comp, Iso.hom_inv_id]
      exact CategoryTheory.Functor.map_id _ _
    simp only [Category.assoc, reassoc_of% hCancel1, Category.id_comp,
      eqToHom_trans_assoc, eqToHom_refl]
    rw [← Category.assoc (homMk (f2.map Ft)), hFt_comp]
  rw [hCast2, hCast0, hCast1, hId2, Category.id_comp] at hEq01
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hEq01
  have hCancel :
      canonicalSphereHomotopyGroupTotalMap hX piY piZ (hQ_f f0 e₁ he_f0) (hlim_f f0 0) (hlim_f f0 1) =
      canonicalSphereHomotopyGroupTotalMap hX piY piZ (hQ_f f1 e₂ he_f1) (hlim_f f1 0) (hlim_f f1 1) := by
    have h1 := congrArg (fun u ↦ eqToHom (congrArg HomotopyCategory.mk
      (castSphereHomotopyGroupData_proj hσ_v0.symm piY)).symm ≫
      u ≫ eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hσ_v2.symm piZ))) hEq01
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h1
  rw [canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piY piZ hQ₁ hlim₁₀ hlim₁₁
      (hQ_f f0 e₁ he_f0) (hlim_f f0 0) (hlim_f f0 1),
    canonicalSphereHomotopyGroupTotalMap_eq_of_cone hX piY piZ hQ₂ hlim₂₀ hlim₂₁
      (hQ_f f1 e₂ he_f1) (hlim_f f1 0) (hlim_f f1 1)]
  exact hCancel

end FamilySphereHomotopyGroupNaturality

/-! ## Section 4: Constructing `PureProp72212Input` and unconditional HTT Lemma 7.2.2.24 -/

section PureProp72212Adapter

variable {X : SSet.{u + 1}} [X.Quasicategory]

private theorem nerveHomotopyEquiv_obj_mk {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (v : (nerve 𝒢) _⦋0⦌) :
    (nerveHomotopyEquiv 𝒢).functor.obj (HomotopyCategory.mk v) = nerveEquiv v := by
  have h := congrArg nerveEquiv (ConcreteCategory.congr_hom
    (congr_app (nerveAdjunction.right_triangle_components (Cat.of 𝒢)) (op ⦋0⦌)) v)
  change (nerveHomotopyEquiv 𝒢).functor.obj
    (nerveEquiv ((nerveAdjunction.unit.app (nerve 𝒢)).app (op ⦋0⦌) v)) = nerveEquiv v at h
  exact (congrArg (nerveHomotopyEquiv 𝒢).functor.obj
    (nerveAdjunction_unit_vertex (C := nerve 𝒢) v)).symm.trans h

omit [X.Quasicategory] in
/-- If `F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X`, then on homotopy categories
`mapHomotopyCategory F ⋙ (nerveHomotopyEquiv 𝒢).functor ⋙ U = mapHomotopyCategory D`. -/
private theorem mapHomotopyCategory_comp_nerveHomotopyEquiv
    {Z : SSet.{u + 1}} {𝒢 : Type (u + 1)} [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X)
    (F : Z ⟶ nerve 𝒢) (D : Z ⟶ (truncatedObjects 0 X : SSet.{u + 1}))
    (hF : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X) :
    mapHomotopyCategory F ⋙ (nerveHomotopyEquiv 𝒢).functor ⋙ U = mapHomotopyCategory D := by
  let εG : hoFunctor.obj (nerve 𝒢) ⟶ Cat.of 𝒢 := nerveAdjunction.counit.app (Cat.of 𝒢)
  let εD : hoFunctor.obj (nerve (discreteObjectsCategory X)) ⟶ Cat.of (discreteObjectsCategory X) :=
    nerveAdjunction.counit.app (Cat.of (discreteObjectsCategory X))
  have hnat : hoFunctor.map (nerveMap U) ≫ εD = εG ≫ U.toCatHom :=
    nerveAdjunction.counit.naturality U.toCatHom
  have htri : hoFunctor.map (truncatedObjectsZeroToNerve X) ≫ εD = 𝟙 _ :=
    nerveAdjunction.left_triangle_components (truncatedObjects 0 X : SSet.{u + 1})
  have hCat : hoFunctor.map F ≫ εG ≫ U.toCatHom = hoFunctor.map D := by
    rw [← hnat, ← Category.assoc, ← hoFunctor.map_comp, hF, hoFunctor.map_comp, Category.assoc,
      htri, Category.comp_id]
  exact congrArg Cat.Hom.toFunctor hCat

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Helper: building the fiber isomorphism, monoid-homomorphism property, and edge compatibility
for a single vertex `z` of `EM_{m+1}(X)` in `pureProp72212InputOfNatural`. -/
private theorem exists_fiberIso_of_natural
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X)
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X))
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t)))
    (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
    {y : X _⦋0⦌}
    (hy : (evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)) = y)
    (piY : SphereHomotopyGroupData hX m y)
    (e_z : Edge ((arrowEndpoint X 0).app (op ⦋0⦌) z.val) y)
    (he_z : e_z.edge = (arrowVertexEdge z.val).edge)
    (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
      (SSet.const y) (SSet.yonedaEquiv.symm e_z.edge)) :
    ∃ fib : (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
      (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
        ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) ≅
      (slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t),
      (letI : PreservesFiniteProducts (CohomologyProductFunctoriality.discreteObjectsInclusion X) :=
          preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
       letI : (CohomologyProductFunctoriality.discreteObjectsInclusion X).Monoidal :=
          Functor.Monoidal.ofChosenFiniteProducts _
       letI := piY.cartSlice
       letI := piY.grpObj
       letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pz) :=
          preservesFiniteProducts_slicePullbackFibreFunctor hX
            (isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ z.property)) Pz
       letI : (slicePullbackFibreFunctor Pz).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
       letI : MonObj ((slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t)) :=
          (slicePullbackFibreFunctor Pz).monObjObj (HomotopyCategory.mk piY.t)
       let Gz : Grp (discreteObjectsCategory X) :=
          toGrp.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))
       letI : MonObj ((CohomologyProductFunctoriality.discreteObjectsInclusion X).obj Gz.X) :=
          (CohomologyProductFunctoriality.discreteObjectsInclusion X).monObjObj Gz.X
       IsMonHom (eqToHom (congrArg (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
           (show Gz.X = U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
             ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))) from
             Functor.congr_obj htogrp ((nerveHomotopyEquiv 𝒢).functor.obj
               ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z))))) ≫
         fib.hom)) ∧
      (∃ (hFz : (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
          (U.obj ((nerveHomotopyEquiv 𝒢).functor.obj
            ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)))) =
          (P.fibreFunctorAt z).obj (HomotopyCategory.mk t)),
        letI : (simplicialOvercategory (SSet.const
          ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
        let piY' := castSphereHomotopyGroupData hy.symm piY
        have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
            SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
          rw [← Category.assoc, hq, SSet.const_comp]
        let hloc_z : IsLocalizationMorphism (truncatedObjectProperty 0 _)
            (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq_z).edge) :=
          (letI := piY'.cartSlice; hPointwise z hq_z (hlim_pt z)).1
        let φ := truncationComparisonIso hq_z (hlim_pt z) piY'.hq piY'.hlim
          (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY'.τ hloc_z piY'.hτ
        have hProj_z : (evalAtVertex z X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection
              (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))).app (op ⦋0⦌) t) =
            (simplicialOvercategoryProjection (SSet.const
              ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))))).app
              (op ⦋0⦌) (sliceValueAt z t) :=
          (ConcreteCategory.congr_hom (NatTrans.congr_app
            (pointSliceMap_projection (evalAtVertex z X) (eilenbergMacLaneTargetVertex X (m + 1)))
            (op ⦋0⦌)) t).symm
        fib.hom ≫ homMk (Pz.edge piY.t) =
          eqToHom hFz ≫
          homMk ((P.edge t).map (evalAtVertex z X)) ≫
          eqToHom (congrArg HomotopyCategory.mk hProj_z) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom ≫
          eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj hy.symm piY))) := by
  subst hy
  have hNerve : (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)) =
      nerveEquiv (F.app (op ⦋0⦌) z) :=
    nerveHomotopyEquiv_obj_mk (F.app (op ⦋0⦌) z)
  generalize hGobj : (nerveHomotopyEquiv 𝒢).functor.obj
      ((SSet.mapHomotopyCategory F).obj (HomotopyCategory.mk z)) = G_obj at hNerve ⊢
  subst hNerve
  let : (simplicialOvercategory (SSet.const
    ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
    (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
  let := piY.cartSlice
  have hq_z : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X =
      SSet.const ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  have hEdge_z : ((basePointEdge (Subcomplex.homOfLE
      (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).map
      (evalAtVertex z X)).edge = e_z.edge :=
    (map_basePointEdge_edge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 1))) z).trans
      he_z.symm
  obtain ⟨θ, hθ_edge⟩ := exists_fibreFunctorAt_iso_edge
    hX.connectivityAmbient.admitsFiniteColimits_op P z hEdge_z Pz
  obtain ⟨hloc, G_slice, hG_mon, hGz_eq, hθ_mon⟩ := hPointwise z hq_z (hlim_pt z)
  let φ : HomotopyCategory.mk (sliceValueAt z t) ≅ HomotopyCategory.mk piY.t :=
    truncationComparisonIso hq_z (hlim_pt z) piY.hq piY.hlim
      (boundaryLastVertex (m + 1)) (cotensorEdgeAt z τ hq_z) piY.τ hloc piY.hτ
  have hFz : (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
        (U.obj (nerveEquiv (F.app (op ⦋0⦌) z))) =
      (P.fibreFunctorAt z).obj (HomotopyCategory.mk t) := by
    have h1 : (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
        U.obj (nerveEquiv (F.app (op ⦋0⦌) z)) :=
      Functor.congr_obj htogrp (nerveEquiv (F.app (op ⦋0⦌) z))
    exact (congrArg (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj h1.symm).trans hGz_eq
  let fib : (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
        (U.obj (nerveEquiv (F.app (op ⦋0⦌) z))) ≅
      (slicePullbackFibreFunctor Pz).obj (HomotopyCategory.mk piY.t) :=
    eqToIso hFz ≪≫ θ.app (HomotopyCategory.mk t) ≪≫ (slicePullbackFibreFunctor Pz).mapIso φ
  refine ⟨fib, ?_, hFz, ?_⟩
  · let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    let : (discreteObjectsInclusion X).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : PreservesFiniteProducts (CohomologyProductFunctoriality.discreteObjectsInclusion X) :=
      preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
    let : (CohomologyProductFunctoriality.discreteObjectsInclusion X).Monoidal :=
      Functor.Monoidal.ofChosenFiniteProducts _
    let : PreservesFiniteProducts Pz.fibreFunctor :=
      preservesFiniteProducts_slicePullbackFibreFunctor hX
        (isFinal_of_mem_pointedObjects (eilenbergMacLaneObjects_le_pointedObjects (m + 1) _ z.property)) Pz
    let : Pz.fibreFunctor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
    let : GrpObj (HomotopyCategory.mk (sliceValueAt z t)) := G_slice
    let : GrpObj (HomotopyCategory.mk piY.t) := piY.grpObj
    have h1 :
        letI := (discreteObjectsInclusion X).monObjObj
          (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
        letI := Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
        IsMonHom (M := (discreteObjectsInclusion X).obj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
          (N := Pz.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
          (eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) :=
      hθ_mon Pz θ
    have h2 : IsMonHom φ.hom :=
      isMonHom_truncationComparisonIso hX hq_z (hlim_pt z) piY.hq piY.hlim
        (cotensorEdgeAt z τ hq_z) piY.τ hloc piY.hτ hG_mon piY.isMonHom_τ
    have h3 :
        letI := Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
        letI := Pz.fibreFunctor.monObjObj (HomotopyCategory.mk piY.t)
        IsMonHom (Pz.fibreFunctor.map φ.hom) := by
      let : MonObj (Pz.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t))) :=
        Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
      let : MonObj (Pz.fibreFunctor.obj (HomotopyCategory.mk piY.t)) :=
        Pz.fibreFunctor.monObjObj (HomotopyCategory.mk piY.t)
      refine ⟨?_, ?_⟩
      · change (Functor.LaxMonoidal.ε Pz.fibreFunctor ≫
            Pz.fibreFunctor.map η[HomotopyCategory.mk (sliceValueAt z t)]) ≫
          Pz.fibreFunctor.map φ.hom =
          Functor.LaxMonoidal.ε Pz.fibreFunctor ≫ Pz.fibreFunctor.map η[HomotopyCategory.mk piY.t]
        rw [Category.assoc, ← Functor.map_comp, h2.one_hom]
      · change (Functor.LaxMonoidal.μ Pz.fibreFunctor _ _ ≫
            Pz.fibreFunctor.map μ[HomotopyCategory.mk (sliceValueAt z t)]) ≫
          Pz.fibreFunctor.map φ.hom =
          (Pz.fibreFunctor.map φ.hom ⊗ₘ Pz.fibreFunctor.map φ.hom) ≫
            Functor.LaxMonoidal.μ Pz.fibreFunctor _ _ ≫
            Pz.fibreFunctor.map μ[HomotopyCategory.mk piY.t]
        rw [Category.assoc, ← Functor.map_comp, h2.mul_hom, Functor.map_comp,
          ← Functor.LaxMonoidal.μ_natural_assoc]
    have hcomp_eq :
        eqToHom (congrArg (CohomologyProductFunctoriality.discreteObjectsInclusion X).obj
            (Functor.congr_obj htogrp (nerveEquiv (F.app (op ⦋0⦌) z)))) ≫ fib.hom =
        (eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) ≫
          Pz.fibreFunctor.map φ.hom := by
      have hfib : fib.hom = eqToHom hFz ≫ θ.hom.app (HomotopyCategory.mk t) ≫
          Pz.fibreFunctor.map φ.hom := rfl
      rw [hfib]
      calc eqToHom _ ≫ eqToHom hFz ≫ θ.hom.app (HomotopyCategory.mk t) ≫ Pz.fibreFunctor.map φ.hom
          = (eqToHom _ ≫ eqToHom hFz) ≫ θ.hom.app (HomotopyCategory.mk t) ≫ Pz.fibreFunctor.map φ.hom :=
              (Category.assoc _ _ _).symm
        _ = eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t) ≫ Pz.fibreFunctor.map φ.hom := by
              rw [eqToHom_trans]
        _ = (eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) ≫ Pz.fibreFunctor.map φ.hom :=
              (Category.assoc _ _ _).symm
    let : MonObj ((discreteObjectsInclusion X).obj
        (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X) :=
      (discreteObjectsInclusion X).monObjObj
        (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
    let : MonObj (Pz.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t))) :=
      Pz.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
    let : MonObj (Pz.fibreFunctor.obj (HomotopyCategory.mk piY.t)) :=
      Pz.fibreFunctor.monObjObj (HomotopyCategory.mk piY.t)
    have h1' : IsMonHom (M := (discreteObjectsInclusion X).obj
          (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
        (N := Pz.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
        (eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) := h1
    have h3' : IsMonHom (Pz.fibreFunctor.map φ.hom) := h3
    have hMonComp :
        IsMonHom (M := (discreteObjectsInclusion X).obj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
          (N := Pz.fibreFunctor.obj (HomotopyCategory.mk piY.t))
          ((eqToHom hGz_eq ≫ θ.hom.app (HomotopyCategory.mk t)) ≫
            Pz.fibreFunctor.map φ.hom) :=
      { one_hom := by
          rw [← Category.assoc, h1'.one_hom, h3'.one_hom]
        mul_hom := by
          rw [← Category.assoc, h1'.mul_hom, Category.assoc, h3'.mul_hom,
            ← Category.assoc, tensorHom_comp_tensorHom] }
    dsimp only
    exact hcomp_eq.symm ▸ hMonComp
  · dsimp only
    have hfib : fib.hom = eqToHom hFz ≫ θ.hom.app (HomotopyCategory.mk t) ≫
        (slicePullbackFibreFunctor Pz).map φ.hom := rfl
    rw [hfib, Category.assoc (eqToHom hFz), Category.assoc (θ.hom.app _)]
    congr 1
    obtain ⟨eφ, heφ⟩ := exists_edge_of_homotopyCategory_hom φ.hom
    have hnat_Pz : (slicePullbackFibreFunctor Pz).map φ.hom ≫ homMk (Pz.edge piY.t) =
        homMk (Pz.edge (sliceValueAt z t)) ≫
          homotopyCategoryMap (simplicialOvercategoryProjection _) φ.hom := by
      rw [← heφ]
      exact (Pz.homMk_edge_naturality eφ).symm
    rw [hnat_Pz, ← Category.assoc (θ.hom.app _), hθ_edge t]
    simp only [castSphereHomotopyGroupData, eqToHom_refl, Category.comp_id, Category.assoc]
    rfl

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Unified constructor of `PureProp72212Input` from the natural homotopy-group equivalence data
produced by `exists_homotopyGroupFunctor_grp_natural` (`m = 0`) or
`exists_homotopyGroupFunctor_commGrp_natural` (`m ≥ 1`). -/
private def pureProp72212InputOfNatural
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (m : ℕ)
    (𝒢 : Type (u + 1)) [Category.{u + 1} 𝒢]
    (U : 𝒢 ⥤ discreteObjectsCategory X) [U.Faithful]
    (toGrp : 𝒢 ⥤ Grp (discreteObjectsCategory X)) [toGrp.Full] [toGrp.Faithful]
    (htogrp : toGrp ⋙ Grp.forget (discreteObjectsCategory X) = U)
    {t : (simplicialOvercategory (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)) :
      (Δ[0] : SSet.{u + 1}) ⟶
        (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X)) _⦋0⦌}
    (P : SlicePullback (SSet.const _) (SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
      (SSet.yonedaEquiv.symm (basePointEdge (Subcomplex.homOfLE
        (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)))).edge))
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1})).obj X}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const (eilenbergMacLaneTargetVertex X (m + 1)))
    (hlim_pt : ∀ z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌,
      IsLimitDiagram (q ≫ evalAtVertex z X))
    (τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1))) t)
    (D : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶
      (truncatedObjects 0 X : SSet.{u + 1}))
    (F : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) ⟶ nerve 𝒢)
    (hFD : F ≫ nerveMap U = D ≫ truncatedObjectsZeroToNerve X)
    (hD_eq : functionSpaceVertexEquiv _ X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t))
    (hEquiv : SimplicialMap.IsCategoricalEquivalence F)
    (hPointwise : ∀ (z : (eilenbergMacLaneObjects X (m + 1) : SSet.{u + 1}) _⦋0⦌)
      [CartesianMonoidalCategory (simplicialOvercategory (SSet.const
        ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1))) :
          (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
      (hq' : simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const _)
      (hlim' : IsLimitDiagram (q ≫ evalAtVertex z X)),
      letI : PreservesFiniteProducts (discreteObjectsInclusion X) :=
        preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
      letI : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := sphereEvaluationGrpObj hq' hlim'
      IsLocalizationMorphism (truncatedObjectProperty 0 _)
        (SSet.yonedaEquiv.symm (cotensorEdgeAt z τ hq').edge) ∧
      ∃ _ : GrpObj (HomotopyCategory.mk (sliceValueAt z t)),
        IsMonHom (homMk (cotensorEdgeAt z τ hq')) ∧
        ∃ h : (discreteObjectsInclusion X).obj (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X =
            (P.fibreFunctorAt z).obj (HomotopyCategory.mk t),
        ∀ {s' : X _⦋0⦌} {e' : Edge s'
            ((evalAtVertex z X).app (op ⦋0⦌) (eilenbergMacLaneTargetVertex X (m + 1)))}
          (P' : SlicePullback (SSet.const s') (SSet.const _) (SSet.yonedaEquiv.symm e'.edge))
          [P'.fibreFunctor.Monoidal]
          (θ : P.fibreFunctorAt z ≅
            mapHomotopyCategory (pointSliceMap (evalAtVertex z X) _) ⋙ P'.fibreFunctor),
          letI := (discreteObjectsInclusion X).monObjObj
            (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X
          letI := P'.fibreFunctor.monObjObj (HomotopyCategory.mk (sliceValueAt z t))
          IsMonHom (M := (discreteObjectsInclusion X).obj
              (toGrp.obj (nerveEquiv (F.app (op ⦋0⦌) z))).X)
            (N := P'.fibreFunctor.obj (HomotopyCategory.mk (sliceValueAt z t)))
            (eqToHom h ≫ θ.hom.app (HomotopyCategory.mk t))) :
    PureProp72212Input hX m 𝒢 U toGrp htogrp := by
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (m + 1)
  have : Z.Quasicategory := fullSubcategory_quasicategory _
  let g : ((ihom Z).obj X) _⦋0⦌ := eilenbergMacLaneTargetVertex X (m + 1)
  have hg_eval (z : Z _⦋0⦌) :
      (evalAtVertex z X).app (op ⦋0⦌) g = (arrowEndpoint X 1).app (op ⦋0⦌) z.val := by
    dsimp only [g, eilenbergMacLaneTargetVertex]
    rw [evalAtVertex_app_functionSpaceVertexEquiv]
    rfl
  have hq_z (z : Z _⦋0⦌) :
      simplicialJoinInr _ _ ≫ q ≫ evalAtVertex z X = SSet.const ((evalAtVertex z X).app (op ⦋0⦌) g) := by
    rw [← Category.assoc, hq, SSet.const_comp]
  let hBuild := fun (z : Z _⦋0⦌)
      (piY : SphereHomotopyGroupData hX m ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
      (Pz : SlicePullback (SSet.const ((arrowEndpoint X 0).app (op ⦋0⦌) z.val))
        (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) z.val))
        (SSet.yonedaEquiv.symm (arrowVertexEdge z.val).edge)) ↦
    exists_fiberIso_of_natural hX m 𝒢 U toGrp htogrp P hq hlim_pt τ F hPointwise z
      (hg_eval z) piY (arrowVertexEdge z.val) rfl Pz
  refine
    { F := F
      isEquiv := hEquiv
      fiberIso := fun p piY Pp ↦ (hBuild p piY Pp).choose
      fiberIso_isMonHom := fun p piY Pp ↦ (hBuild p piY Pp).choose_spec.1
      fiberIso_naturality := fun {p p'} α piY piZ Pp Pq {e} he {Q} hQ hlim₀ hlim₁ ↦ ?_ }
  obtain ⟨hFp, hEdge_p⟩ := (hBuild p piY Pp).choose_spec.2
  obtain ⟨hFp', hEdge_p'⟩ := (hBuild p' piZ Pq).choose_spec.2
  obtain ⟨f, hf⟩ : ∃ f : Edge p p', homMk f = α := exists_edge_of_homotopyCategory_hom α
  let G_tgt : Z ⟶ X :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 1)) ≫
      pointedObjectsTarget X
  have hG_tgt : (functionSpaceVertexEquiv Z X).symm g = G_tgt :=
    Equiv.symm_apply_apply _ _
  let e_f : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p.val) ((arrowEndpoint X 1).app (op ⦋0⦌) p'.val) :=
    f.map G_tgt
  have he_f_eq : homMk e = homMk e_f := by
    rw [he, ← hf]; rfl
  have he_f_edge : e_f.edge = (f.map ((functionSpaceVertexEquiv Z X).symm g)).edge := by
    rw [hG_tgt]
  have hQ_f : simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X =
      SSet.const (arrowVertexOfEdge e_f) := by
    rw [← Category.assoc, hq, SSet.const_comp, pre_edge_app_eq_arrowVertexOfEdge,
      arrowVertexOfEdge_eq, arrowVertexOfEdge_eq, he_f_edge]
  have hQ_f' : simplicialJoinInr _ _ ≫ q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X =
      SSet.const (arrowVertexOfEdge (e_f.ofEq (hg_eval p).symm (hg_eval p').symm)) := by
    rw [hQ_f, arrowVertexOfEdge_eq, arrowVertexOfEdge_eq]; rfl
  have hlim_f0 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 0) := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 0]; exact hlim_pt p
  have hlim_f1 : IsLimitDiagram ((q ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app X) ≫
      arrowEndpoint X 1) := by
    rw [Category.assoc, pre_edge_comp_arrowEndpoint f 1]; exact hlim_pt p'
  let piY' := castSphereHomotopyGroupData (hg_eval p).symm piY
  let piZ' := castSphereHomotopyGroupData (hg_eval p').symm piZ
  have hloc_p : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p τ (hq_z p)).edge) :=
    (letI := piY'.cartSlice; hPointwise p (hq_z p) (hlim_pt p)).1
  have hloc_p' : IsLocalizationMorphism (truncatedObjectProperty 0 _)
      (SSet.yonedaEquiv.symm (cotensorEdgeAt p' τ (hq_z p')).edge) :=
    (letI := piZ'.cartSlice; hPointwise p' (hq_z p') (hlim_pt p')).1
  have hTot_cast := canonicalSphereHomotopyGroupTotalMap_castBase hX (hg_eval p).symm (hg_eval p').symm
    piY piZ hQ_f hQ_f' hlim_f0 hlim_f1
  have hTot_fam := family_eval_totalMap hX hq τ f (hlim_pt p) (hlim_pt p')
    (hq_z p) (hq_z p') hloc_p hloc_p' piY' piZ'
    (e_f.ofEq (hg_eval p).symm (hg_eval p').symm) he_f_edge hQ_f' hlim_f0 hlim_f1
  have hTot_eq :
      canonicalSphereHomotopyGroupTotalMap hX piY piZ hQ hlim₀ hlim₁ =
        eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p).symm piY)).symm ≫
        canonicalSphereHomotopyGroupTotalMap hX piY' piZ' hQ_f' hlim_f0 hlim_f1 ≫
        eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p').symm piZ)) := by
    rw [canonicalSphereHomotopyGroupTotalMap_eq_of_homMk_eq hX he_f_eq piY piZ
      hQ hlim₀ hlim₁ hQ_f hlim_f0 hlim_f1, hTot_cast]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  rw [hTot_eq, hTot_fam, ← Category.assoc _ (homMk (Pp.edge piY.t)), hEdge_p, hEdge_p']
  obtain ⟨ηEval, hη⟩ := exists_natTrans_evalAtVertex (C := X) f
  let FD : Z ⟶ X := D ≫ (truncatedObjects 0 X).ι
  let Ft : Z ⟶ X := (functionSpaceVertexEquiv Z X).symm
    ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)
  have hη_D := hη FD ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t)) hD_eq
  have hη_t := hη Ft ((simplicialOvercategoryProjection _).app (op ⦋0⦌) t) (Equiv.apply_symm_apply _ _)
  have hNat_P : homMk ((P.edge t).map (evalAtVertex p X)) ≫ ηEval.app (HomotopyCategory.mk _) =
      ηEval.app (HomotopyCategory.mk _) ≫ homMk ((P.edge t).map (evalAtVertex p' X)) :=
    ηEval.naturality (homMk (P.edge t))
  rw [hη_D, hη_t] at hNat_P
  have hFunc_FD :
      mapHomotopyCategory F ⋙ (nerveHomotopyEquiv 𝒢).functor ⋙ U ⋙
          CohomologyProductFunctoriality.discreteObjectsInclusion X =
        mapHomotopyCategory FD := by
    have h1 := mapHomotopyCategory_comp_nerveHomotopyEquiv U F D hFD
    have h2 : mapHomotopyCategory D ⋙
        CohomologyProductFunctoriality.discreteObjectsInclusion X = mapHomotopyCategory FD :=
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp D (truncatedObjects 0 X).ι)).symm
    rw [← CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc (mapHomotopyCategory F), h1, h2]
  have hFD_map :
      (CohomologyProductFunctoriality.discreteObjectsInclusion X).map
          (U.map ((nerveHomotopyEquiv 𝒢).functor.map ((SSet.mapHomotopyCategory F).map α))) =
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫
          homMk (f.map FD) ≫
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
            K.obj (HomotopyCategory.mk p')) hFunc_FD.symm) := by
    rw [← hf]
    have key {K₁ K₂ : Z.HomotopyCategory ⥤ X.HomotopyCategory} (hK : K₁ = K₂)
        {a b : Z.HomotopyCategory} (u : a ⟶ b) :
        K₁.map u = eqToHom (congrArg (fun K ↦ K.obj a) hK) ≫ K₂.map u ≫
          eqToHom (congrArg (fun K ↦ K.obj b) hK.symm) := by
      subst hK
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact key hFunc_FD (homMk f)
  have hCancel_p :
      homotopyCategoryMap
          (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g)))
          (truncationComparisonIso (hq_z p) (hlim_pt p) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt p τ (hq_z p)) piY'.τ
            hloc_p piY'.hτ).hom ≫
        homotopyCategoryMap
          (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p X).app (op ⦋0⦌) g)))
          (truncationComparisonIso (hq_z p) (hlim_pt p) piY'.hq piY'.hlim
            (boundaryLastVertex (m + 1)) (cotensorEdgeAt p τ (hq_z p)) piY'.τ
            hloc_p piY'.hτ).inv = 𝟙 _ := by
    rw [← homotopyCategoryMap_comp, Iso.hom_inv_id]
    exact CategoryTheory.Functor.map_id _ _
  rw [hFD_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [reassoc_of% hCancel_p, eqToHom_trans_assoc]
  have hNat_P' :
      eqToHom hFp ≫
        homMk ((P.edge t).map (evalAtVertex p X)) ≫
        eqToHom (congrArg HomotopyCategory.mk (show Ft.app (op ⦋0⦌) p =
            (evalAtVertex p X).app (op ⦋0⦌)
              ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) by
          dsimp only [Ft]
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply]).symm) ≫
        homMk (f.map Ft) ≫
        eqToHom (congrArg HomotopyCategory.mk (show Ft.app (op ⦋0⦌) p' =
            (evalAtVertex p' X).app (op ⦋0⦌)
              ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) by
          dsimp only [Ft]
          rw [← evalAtVertex_app_functionSpaceVertexEquiv, Equiv.apply_symm_apply])) =
      eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
          K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫
        homMk (f.map FD) ≫
        eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
          K.obj (HomotopyCategory.mk p')) hFunc_FD.symm) ≫
        eqToHom hFp' ≫
        homMk ((P.edge t).map (evalAtVertex p' X)) := by
    have hClean {a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : X.HomotopyCategory}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) (hd : d₁ = d₂)
        {ab : a₂ ⟶ b₂} {bd : b₁ ⟶ d₁} {ac : a₁ ⟶ c₁} {cd : c₂ ⟶ d₂}
        (h : ab ≫ eqToHom hb.symm ≫ bd ≫ eqToHom hd =
          (eqToHom ha.symm ≫ ac ≫ eqToHom hc) ≫ cd) :
        eqToHom ha ≫ ab ≫ eqToHom hb.symm ≫ bd ≫ eqToHom hd =
          ac ≫ eqToHom hc ≫ cd := by
      subst ha hb hc hd
      simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h
    have hMain := hClean
      (show (mapHomotopyCategory FD).obj (HomotopyCategory.mk p) =
          (P.fibreFunctorAt p).obj (HomotopyCategory.mk t) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv FD p).symm.trans
          (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) hD_eq)))
      (show (mapHomotopyCategory Ft).obj (HomotopyCategory.mk p) =
          HomotopyCategory.mk ((evalAtVertex p X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv Ft p).symm.trans
          (congrArg ((evalAtVertex p X).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _))))
      (show (mapHomotopyCategory FD).obj (HomotopyCategory.mk p') =
          (P.fibreFunctorAt p').obj (HomotopyCategory.mk t) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv FD p').symm.trans
          (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) hD_eq)))
      (show (mapHomotopyCategory Ft).obj (HomotopyCategory.mk p') =
          HomotopyCategory.mk ((evalAtVertex p' X).app (op ⦋0⦌)
            ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t)) from
        congrArg HomotopyCategory.mk ((evalAtVertex_app_functionSpaceVertexEquiv Ft p').symm.trans
          (congrArg ((evalAtVertex p' X).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _))))
      (by convert hNat_P using 1)
    have hPrem := congrArg (eqToHom (congrArg (fun K : Z.HomotopyCategory ⥤ X.HomotopyCategory ↦
        K.obj (HomotopyCategory.mk p)) hFunc_FD) ≫ ·) hMain
    simpa only [Category.assoc, eqToHom_trans_assoc] using hPrem
  have hTail := congrArg (· ≫
    eqToHom (congrArg HomotopyCategory.mk (by
      change (evalAtVertex p' X).app (op ⦋0⦌)
          ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t) =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g))).app
          (op ⦋0⦌) (sliceValueAt p' t)
      exact (ConcreteCategory.congr_hom
        (NatTrans.congr_app (pointSliceMap_projection (evalAtVertex p' X) g) (op ⦋0⦌)) t).symm)) ≫
    homotopyCategoryMap
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex p' X).app (op ⦋0⦌) g)))
        (truncationComparisonIso (hq_z p') (hlim_pt p') piZ'.hq piZ'.hlim
          (boundaryLastVertex (m + 1)) (cotensorEdgeAt p' τ (hq_z p')) piZ'.τ
          hloc_p' piZ'.hτ).hom ≫
    eqToHom (congrArg HomotopyCategory.mk (castSphereHomotopyGroupData_proj (hg_eval p').symm piZ)))
    hNat_P'
  simpa only [Category.assoc, eqToHom_trans_assoc] using hTail

/-- The degree-one sphere classifier with its comparison to the loop group functor.
Keeping this homotopy identifies the fibre at the chosen inverse image of a group. -/
theorem exists_pureProp72212GrpInput_areHomotopic (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] :
    ∃ em : PureProp72212GrpInput hX,
      AreHomotopic em.F (eilenbergMacLaneOneToGrp hX.connectivityAmbient) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X 1
  let g := eilenbergMacLaneTargetVertex X 1
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily 1 (boundaryLastVertex 1) g
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hX.connectivityAmbient.isCartesianFibration Z)
    (basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) 1)))
  obtain ⟨q, hq, hlim, hlim_pt⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[2] : SSet.{u + 1}) ⟶ (ihom Z).obj X) fun z ↦
    hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[2] : SSet.{u + 1})
      (SSet.const g ≫ evalAtVertex z X)
  obtain ⟨τ, L, D, F, hLb, -, hD, hFD, hF, hEquiv, hPt⟩ :=
    hX.exists_homotopyGroupFunctor_grp_natural hb P hq hlim
  have hD_eq : functionSpaceVertexEquiv Z X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  exact ⟨pureProp72212InputOfNatural hX 0 (Grp (discreteObjectsCategory X))
    (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl P hq hlim_pt τ D F hFD hD_eq hEquiv
    (fun z _ hq' hlim' ↦ by
      obtain ⟨hloc, G, hG, -, -, hFz, hMon⟩ := hPt z hq' hlim'
      exact ⟨hloc, G, hG, hFz, hMon⟩), hF⟩

/-- **Unconditional adapter for `n = 1` (`𝒢 = Grp(Disc(X))`):** constructs `PureProp72212GrpInput`
directly from `IsInfinityTopos.exists_homotopyGroupFunctor_grp_natural`
(HTT Proposition 7.2.2.12(2)). -/
theorem nonempty_pureProp72212GrpInput (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)] :
    Nonempty (PureProp72212GrpInput hX) := by
  obtain ⟨em, _⟩ := exists_pureProp72212GrpInput_areHomotopic hX
  exact ⟨em⟩

/-- In degrees `m + 2`, the adapter for HTT Proposition 7.2.2.12(3) can be chosen with its
comparison to the iterated-loop classification. -/
theorem exists_pureProp72212CommGrpInput_areHomotopic (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] (m : ℕ) :
    ∃ em : PureProp72212CommGrpInput hX m,
      AreHomotopic em.F (eilenbergMacLaneToCommGrp hX.connectivityAmbient
        (SiteSheafUniversalProperty.giraud hX).2.2.2 m) := by
  let : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    preservesFiniteProducts_discreteObjectsInclusion hX.connectivityAmbient.admitsFiniteColimits_op
  let : (discreteObjectsInclusion X).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects X (m + 2)
  let g := eilenbergMacLaneTargetVertex X (m + 2)
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroupFamily (m + 2) (boundaryLastVertex (m + 2)) g
  obtain ⟨P⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      hX.connectivityAmbient.isCartesianFibration Z)
    (basePointEdge (Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (C := X) (m + 2))))
  obtain ⟨q, hq, hlim, hlim_pt⟩ := exists_pointwiseLimitDiagram
    (SSet.const g : (∂Δ[m + 3] : SSet.{u + 1}) ⟶ (ihom Z).obj X) fun z ↦
    hX.connectivityAmbient.exists_isLimitDiagram (∂Δ[m + 3] : SSet.{u + 1})
      (SSet.const g ≫ evalAtVertex z X)
  obtain ⟨τ, L, D, F, hLb, -, hD, hFD, hF, hEquiv, hPt⟩ :=
    hX.exists_homotopyGroupFunctor_commGrp_natural hb P hq hlim
  have hD_eq : functionSpaceVertexEquiv Z X (D ≫ (truncatedObjects 0 X).ι) =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) t) := by
    rw [hD, ← (P.arrow b).tgt_eq, ← hLb, (basePointEdge L).tgt_eq]
  exact ⟨pureProp72212InputOfNatural hX (m + 1) (CommGrp (discreteObjectsCategory X))
    (CommGrp.forget (discreteObjectsCategory X)) (CommGrp.forget₂Grp (discreteObjectsCategory X))
    rfl P hq hlim_pt τ D F hFD hD_eq hEquiv
    (fun z _ hq' hlim' ↦ by
      obtain ⟨hloc, G, hG, -, -, hFz, hMon⟩ := hPt z hq' hlim'
      exact ⟨hloc, G, hG, hFz, hMon⟩), hF⟩

/-- The unconditional group-compatible adapter for HTT Proposition 7.2.2.12(3). -/
theorem nonempty_pureProp72212CommGrpInput (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)] (m : ℕ) :
    Nonempty (PureProp72212CommGrpInput hX m) := by
  obtain ⟨em, _⟩ := exists_pureProp72212CommGrpInput_areHomotopic hX m
  exact ⟨em⟩

private theorem inducedSliceEndOfBanding_castGrpObj
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {G₁ G₂ : GrpObj (HomotopyCategory.mk A.val)} (hG : G₁ = G₂)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA = coprod.desc (SSet.const K) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) K}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (bandK : @GerbeBanding X _ hX _ m K A G₂ _ hqA hlimA _ _ hA₁ hA₂)
    (bandx : @GerbeBanding X _ hX _ m x A G₂ _ hqAx hlimAx _ _ hAx₁ hAx₂)
    (f : HomotopyCategory.mk K ⟶ HomotopyCategory.mk x) :
    @inducedSliceEndOfBanding X _ hX _ m K x A G₁ _ hqA hlimA _ _ hA₁ hA₂ _ hqAx hlimAx _ _ hAx₁ hAx₂
      (hG.symm ▸ bandK) (hG.symm ▸ bandx) f =
    @inducedSliceEndOfBanding X _ hX _ m K x A G₂ _ hqA hlimA _ _ hA₁ hA₂ _ hqAx hlimAx _ _ hAx₁ hAx₂
      bandK bandx f := by
  subst hG; rfl

/-- **Unconditional HTT Lemma 7.2.2.24 for `n = 1` with fixed bandings (trivial Kan fibration).**
Eliminates the `PureProp72212GrpInput` hypothesis using `nonempty_pureProp72212GrpInput`. -/
theorem rlp_monomorphisms_bandedGerbePrecomposition_grp
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe 1 x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : Grp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 x A hqAx hlimAx hAx₁ hAx₂) :
    letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
    (monomorphisms SSet.{u + 1}).rlp
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f =
              𝟙 _))) := by
  obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
      U_A_iso)
  have hMain := rlp_monomorphisms_bandedGerbePrecomposition_of_prop72212 hX 0 u x ht hu hx A
    hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
    (Grp (discreteObjectsCategory X)) (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em
    A_obj U_A_iso (hG.symm ▸ bandK) (hG.symm ▸ bandx)
  have hPred :
      (bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
          hqAx hlimAx hAx₁ hAx₂ (Grp (discreteObjectsCategory X))
          (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_obj U_A_iso
          (hG.symm ▸ bandK) (hG.symm ▸ bandx)).homPred =
      (fun f ↦
        (letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
         inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) =
          𝟙 _) := by
    funext f
    unfold BandedGerbeEMInput.homPred
    exact congrArg (· = 𝟙 _)
      (inducedSliceEndOfBanding_castGrpObj hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
        bandK bandx f)
  rwa [hPred] at hMain

/-- **Unconditional HTT Lemma 7.2.2.24 for `n = 1` with fixed bandings (homotopy equivalence).** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_unconditional
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe 1 (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe 1 x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : Grp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
      GerbeBanding hX 0 x A hqAx hlimAx hAx₁ hAx₂) :
    letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f =
              𝟙 _))) := by
  obtain ⟨em⟩ := nonempty_pureProp72212GrpInput hX
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A A_obj
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : 𝟭 (Grp (discreteObjectsCategory X)) ⋙ Grp.forget _ = Grp.forget _) A_obj)
      U_A_iso)
  have hMain := hasSimplicialHomotopyInverse_bandedGerbePrecomposition_grp_of_prop72212 hX u x ht hu
    hx A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ em A_obj U_A_iso bandK bandx
  have hPred :
      (bandedGerbeEMInputOfPureProp72212 hX 0 u x ht hu hx A hqA hlimA hA₁ hA₂
          hqAx hlimAx hAx₁ hAx₂ (Grp (discreteObjectsCategory X))
          (Grp.forget (discreteObjectsCategory X)) (𝟭 _) rfl em A_obj U_A_iso
          (hG.symm ▸ bandK) (hG.symm ▸ bandx)).homPred =
      (fun f ↦
        (letI := grpObjOfDiscreteIso hX A A_obj U_A_iso
         inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) =
          𝟙 _) := by
    funext f
    unfold BandedGerbeEMInput.homPred
    exact congrArg (· = 𝟙 _)
      (inducedSliceEndOfBanding_castGrpObj hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
        bandK bandx f)
  rwa [hPred] at hMain

/-- **Unconditional HTT Lemma 7.2.2.24 for `n = m + 2 ≥ 2` with fixed bandings
(trivial Kan fibration).** Eliminates `PureProp72212CommGrpInput` using
`nonempty_pureProp72212CommGrpInput`. -/
theorem rlp_monomorphisms_bandedGerbePrecomposition_commGrp
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 2) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) x A hqAx hlimAx hAx₁ hAx₂) :
    letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
    (monomorphisms SSet.{u + 1}).rlp
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f =
              𝟙 _))) := by
  obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput hX m
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ = CommGrp.forget _)
        A_obj)
      U_A_iso)
  have hMain := rlp_monomorphisms_bandedGerbePrecomposition_of_prop72212 hX (m + 1) u x ht hu hx A
    hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
    (CommGrp (discreteObjectsCategory X)) (CommGrp.forget (discreteObjectsCategory X))
    (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em
    A_obj U_A_iso (hG.symm ▸ bandK) (hG.symm ▸ bandx)
  have hPred :
      (bandedGerbeEMInputOfPureProp72212 hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
          hqAx hlimAx hAx₁ hAx₂ (CommGrp (discreteObjectsCategory X))
          (CommGrp.forget (discreteObjectsCategory X))
          (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_obj U_A_iso
          (hG.symm ▸ bandK) (hG.symm ▸ bandx)).homPred =
      (fun f ↦
        (letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
         inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) =
          𝟙 _) := by
    funext f
    unfold BandedGerbeEMInput.homPred
    exact congrArg (· = 𝟙 _)
      (inducedSliceEndOfBanding_castGrpObj hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
        bandK bandx f)
  rwa [hPred] at hMain

/-- **Unconditional HTT Lemma 7.2.2.24 for `n = m + 2 ≥ 2` with fixed bandings
(homotopy equivalence).** -/
theorem hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp_unconditional
    (hX : IsInfinityTopos.{u, u + 1} X) (m : ℕ)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (u : ArrowShape.{u + 1} ⟶ X) (x : X _⦋0⦌)
    (ht : IsFinal X (SSet.yonedaEquiv (sourcePoint ≫ u)))
    (hu : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (hx : IsGerbe (m + 2) x)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    {qA : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqA : simplicialJoinInr _ _ ≫ qA =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u))) (SSet.const A.val))
    (hlimA : IsLimitDiagram qA)
    {πA₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA))
      (SSet.yonedaEquiv (targetPoint ≫ u))}
    {πA₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qA)) A.val}
    (hA₁ : SSet.yonedaEquiv.symm πA₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qA)
    (hA₂ : SSet.yonedaEquiv.symm πA₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qA)
    {qAx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqAx : simplicialJoinInr _ _ ≫ qAx = coprod.desc (SSet.const x) (SSet.const A.val))
    (hlimAx : IsLimitDiagram qAx)
    {πAx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) x}
    {πAx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qAx)) A.val}
    (hAx₁ : SSet.yonedaEquiv.symm πAx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qAx)
    (hAx₂ : SSet.yonedaEquiv.symm πAx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qAx)
    (A_obj : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_obj.X ≅ HomotopyCategory.mk A)
    (bandK :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)) A hqA hlimA hA₁ hA₂)
    (bandx :
      letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
      GerbeBanding hX (m + 1) x A hqAx hlimAx hAx₁ hAx₂) :
    letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
    HasSimplicialHomotopyInverse
      (summandPrecompositionMap u (SSet.const x)
        (compositionSummandOfHomPred u x
          (fun f ↦
            inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f =
              𝟙 _))) := by
  obtain ⟨em⟩ := nonempty_pureProp72212CommGrpInput hX m
  have hG := grpObjOfDiscreteIso_eq_of_hom_eq hX A ((CommGrp.forget₂Grp _).obj A_obj)
    (eqToIso_refl_trans_hom
      (Functor.congr_obj
        (rfl : CommGrp.forget₂Grp (discreteObjectsCategory X) ⋙ Grp.forget _ = CommGrp.forget _)
        A_obj)
      U_A_iso)
  have hMain := hasSimplicialHomotopyInverse_bandedGerbePrecomposition_commGrp_of_prop72212 hX m u x
    ht hu hx A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ em A_obj U_A_iso bandK bandx
  have hPred :
      (bandedGerbeEMInputOfPureProp72212 hX (m + 1) u x ht hu hx A hqA hlimA hA₁ hA₂
          hqAx hlimAx hAx₁ hAx₂ (CommGrp (discreteObjectsCategory X))
          (CommGrp.forget (discreteObjectsCategory X))
          (CommGrp.forget₂Grp (discreteObjectsCategory X)) rfl em A_obj U_A_iso
          (hG.symm ▸ bandK) (hG.symm ▸ bandx)).homPred =
      (fun f ↦
        (letI := grpObjOfDiscreteIso hX A ((CommGrp.forget₂Grp _).obj A_obj) U_A_iso
         inducedSliceEndOfBanding hX A hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂ bandK bandx f) =
          𝟙 _) := by
    funext f
    unfold BandedGerbeEMInput.homPred
    exact congrArg (· = 𝟙 _)
      (inducedSliceEndOfBanding_castGrpObj hX A hG hqA hlimA hA₁ hA₂ hqAx hlimAx hAx₁ hAx₂
        bandK bandx f)
  rwa [hPred] at hMain

end PureProp72212Adapter

end

end HigherToposTheory.BandedGerbeEMAdapter
