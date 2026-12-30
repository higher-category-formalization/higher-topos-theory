module

public import HigherToposTheory.Chapter4.RepresentableRightFibrations
public import HigherToposTheory.Chapter6.SliceTautologicalArrow
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter2.FibrationClasses
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter5.RightFibrationPresheaves
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter6.PresentableFullSubcategories
import all HigherToposTheory.Chapter6.RelativeHomotopyMappingSpaces
import HigherToposTheory.Chapter5.ArrowLimits

/-!
# The product of the original compact endpoint families

A product cone of the two representing vertices produces one point
slice over the original parameter, with a map to the actual endpoint pair.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet MorphismProperty
open LeanFormalizations.Quasicategories
open HigherToposTheory SliceClassification RelativeHomotopyBoundary
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- A product cone for two represented endpoints supplies one actual
point slice over the product, with its map to the strict pair of endpoints. -/
theorem exists_compactCommaEndpointProductChart
    {Y R : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (q : R ⟶ Y) (hq : rightFibrations q) (z : R _⦋0⦌)
    (hz : RightFibrationPointwiseEquivalence (rightFibrationSliceRepresentative q hq z)) :
    ∃ (W : Y _⦋0⦌) (m : sliceOver W ⟶ pullback q q),
      categoricalEquivalences m ∧ m ≫ pullback.fst q q ≫ q = sliceProj W := by
  let U := q.app (op ⦋0⦌) z
  let r := rightFibrationSliceRepresentative q hq z
  let k := rightFibrationBaseSlice q z
  let b : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const U
  have hb : SSet.const (X := Δ[0]) z ≫ q = b := SSet.const_comp _ _
  let I₀ : Over.mk (simplicialOvercategoryProjection b) ≅ Over.mk (leftJoinExtensionsProjection b) :=
    Over.isoMk (simplicialOvercategoryIsoShared b) (simplicialOvercategoryIsoShared_projection b)
  let I : Over.mk (sliceProj U) ≅ k := I₀ ≪≫
    eqToIso (congrArg (fun f ↦ Over.mk (leftJoinExtensionsProjection f)) hb.symm)
  let e : Over.mk (sliceProj U) ⟶ Over.mk q := I.hom ≫ r
  have heY : e.left ≫ q = sliceProj U := e.w
  have he : categoricalEquivalences e.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso I.hom.left)
    (((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence r
      (rightFibrations_leftJoinExtensionsProjection _) hq).1 hz).categoricalEquivalences)
  let : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  let : InnerFibration q := ((isRightFibration_iff_rightFibrations q).2 hq).innerFibration
  let : R.Quasicategory := quasicategory_of_innerFibration q
  let RF := IsRightFibration.isCartesianFibration (isRightFibration_simplicialOvercategoryProjection b)
  let RF' := ((isRightFibration_iff_rightFibrations q).2 hq).isCartesianFibration
  let prodMap : pullback (sliceProj U) (sliceProj U) ⟶ pullback q q :=
    pullback.lift (pullback.fst _ _ ≫ e.left) (pullback.snd _ _ ≫ e.left) (by
      rw [Category.assoc, Category.assoc, heY]; exact pullback.condition)
  have hProd : categoricalEquivalences prodMap :=
    categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback q q)
      RF.quasicategoryIsofibrations RF'.quasicategoryIsofibrations
      ((Category.comp_id _).trans heY.symm) ((Category.comp_id _).trans heY.symm)
      he (categoricalEquivalences.id_mem _) he (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  obtain ⟨P⟩ := exists_evaluatedProduct.{u, u + 1} ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory Y).1 hY.isPresentableQuasicategory) U U
  let k₀ := HigherToposTheory.simplicialJoinInl (Δ[0] : SSet.{u + 1}) ((Δ[0] : SSet.{u + 1}) ⨿ Δ[0])
  let W := SSet.yonedaEquiv (k₀ ≫ P.cone)
  let b₀ : (Δ[0] : SSet.{u + 1}) ⟶ Y := SSet.const W
  have hW : k₀ ≫ P.cone = b₀ := by
    apply SSet.yonedaEquiv.injective
    exact (SSet.yonedaEquiv_const _).symm
  let a := simplicialOvercategoryRestrict k₀ hW
  let Z := simplicialOvercategory P.cone
  have ha : (monomorphisms SSet.{u + 1}).rlp a := by
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact HigherToposTheory.Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne _ (leftAnodyneExtensions_simplicialJoinInl_point _) hW
  have haY : a ≫ sliceProj W = simplicialOvercategoryProjection P.cone :=
    simplicialOvercategoryRestrict_projection _ _
  let v := initial.to (sliceOver W)
  have sq : CommSq (initial.to Z) v a (𝟙 (sliceOver W)) := ⟨initial.hom_ext _ _⟩
  obtain ⟨l⟩ := ((ha v (MorphismProperty.monomorphisms.infer_property v)).sq_hasLift sq).exists_lift
  have hl : categoricalEquivalences l.l :=
    categoricalEquivalences.of_postcomp _ _ (categoricalEquivalence_of_rlp_monomorphisms ha)
      (l.fac_right.symm ▸ categoricalEquivalences.id_mem _)
  let c : Z ⟶ pullback (sliceProj U) (sliceProj U) := productConeToPair P
  have hc : categoricalEquivalences c := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact productConeToPair_trivialKanFibrations P
  have hcY : c ≫ pullback.fst (sliceProj U) (sliceProj U) ≫ sliceProj U =
      simplicialOvercategoryProjection P.cone := by
    let r₀ := simplicialOvercategoryRestrict (p := pairDiagram U U) coprod.inl (coprod.inl_desc _ _)
    have hfst : (pairSlicesIso U U).hom ≫ pullback.fst (sliceProj U) (sliceProj U) = r₀ :=
      (pairSlices_isPullback U U).isoPullback_hom_fst
    dsimp only [c, productConeToPair]
    simp only [Category.assoc, reassoc_of% hfst]
    dsimp only [r₀, productConeRestriction]
    rw [simplicialOvercategoryRestrict_projection, simplicialOvercategoryRestrict_projection]
  refine ⟨W, l.l ≫ c ≫ prodMap, categoricalEquivalences.comp_mem _ _ hl
    (categoricalEquivalences.comp_mem _ _ hc hProd), ?_⟩
  have hProdY : prodMap ≫ pullback.fst q q ≫ q =
      pullback.fst (sliceProj U) (sliceProj U) ≫ sliceProj U := by
    rw [← Category.assoc, show prodMap ≫ pullback.fst q q = pullback.fst _ _ ≫ e.left
      from pullback.lift_fst _ _ _, Category.assoc, heY]
  simp only [Category.assoc, hProdY, hcY, ← haY]
  rw [← Category.assoc, l.fac_right, Category.id_comp]


end
end HigherToposTheory
