module

public import HigherToposTheory.Chapter3.CartesianCotensorRestriction
public import HigherToposTheory.Chapter7.CompactArrowPointComma
public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.UniversalArrows
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms

/-!
# Transport of arrows between compact comma endpoints

A Cartesian family of vertical arrows in the compact comma projects to
a pullback square in the slice over the fixed target. This keeps the
actual source and target maps of the transported arrow.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd)
open LeanFormalizations.Quasicategories
open HigherToposTheory.SliceClassification (sliceProj sliceOver)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev interval : SSet.{u + 1} := Δ[1]

private theorem arrowTranspose_postcompose {C D : SSet.{u + 1}}
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj C) (f : C ⟶ D) :
    arrowTranspose e ≫ (ihom Δ[1]).map f = arrowTranspose (e ≫ (ihom Δ[1]).map f) := by
  simp only [arrowTranspose, ← curry_natural_right, uncurry_natural_right, Category.assoc]

private theorem arrowTranspose_identityFamily {Y : SSet.{u + 1}} (b : Δ[1] ⟶ Y) :
    arrowTranspose (curry (snd Δ[1] Δ[1] ≫ b)) = SSet.const ((arrowVertexEquiv Y).symm b) := by
  let v := (arrowVertexEquiv Y).symm b
  let t := stdSimplex.isTerminalObj₀.from (interval : SSet.{u + 1})
  have h : (SSet.const (X := interval) v) = t ≫ SSet.const v :=
    (SSet.comp_const t v).symm
  apply uncurry_injective
  simp only [arrowTranspose, uncurry_curry,
    CartesianMonoidalCategory.braiding_hom_snd_assoc]
  change fst interval interval ≫ b = uncurry (SSet.const (X := interval) v)
  rw [h, uncurry_natural_left, uncurry_arrowVertexEquiv_symm,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Transport in the actual degree-one Cartesian cotensor takes a vertical
arrow of the compact comma to a pullback of its original map to the fixed
target slice. The square is obtained by evaluating the same cotensor edge. -/
theorem isCartesianEdge_compactCommaCounitTransport
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ (cartesianEdgeSubcomplex
      (leftFibrationCotensorProjection (compactArrowPointCommaBase Y F) Δ[1])).toSSet) :
    let p := compactArrowPointCommaBase Y F
    let d := e ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p Δ[1])).ι ≫
      pullback.fst ((ihom Δ[1]).map p) (curry (snd Δ[1] Y))
    IsCartesianEdge (arrowEndpoint (sliceOver F) 1)
      (d ≫ (ihom Δ[1]).map (compactArrowPointCommaSlice Y F)) := by
  intro p d
  let E := compactArrowPointComma Y F
  let A := (ihom interval).obj Y
  let v := e ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p interval)).ι
  let B := compactArrowPointCommaEval Y F
  let b := v ≫ leftFibrationCotensorProjection p interval
  let f := arrowTranspose d ≫ (ihom interval).map B
  let hYCart := EtaleSliceFibration.isCartesianFibration_targetEval hY
  let hp := isCartesianFibration_compactArrowPointCommaBase hY F
  have hd : d ≫ (ihom interval).map p = curry (snd interval interval ≫ b) := by
    change (v ≫ cotensorFst p interval) ≫ (ihom interval).map p = _
    rw [Category.assoc, show cotensorFst p interval ≫ (ihom interval).map p =
      leftFibrationCotensorProjection p interval ≫ curry (snd interval Y) from pullback.condition]
    apply uncurry_injective
    rw [← Category.assoc, uncurry_natural_left, uncurry_curry, uncurry_curry,
      CartesianMonoidalCategory.whiskerLeft_snd]
  have hdCart (i : Fin 2) : IsCartesianEdge p (d ≫ arrowEndpoint E i) := by
    have h := ((isCartesianFibration_ihom_map hp interval).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback ((ihom interval).map p) (curry (snd interval Y))) v).1
      (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι e)
    exact (isCartesianEdge_ihom_map_iff hp interval d).1 h (stdSimplex.obj₀Equiv.symm i)
  have hF (i : Fin 2) : IsCartesianEdge (arrowEndpoint Y 1)
      (d ≫ arrowEndpoint E i ≫ B) := by
    rw [← Category.assoc, isCartesianEdge_arrowTarget_iff_isPullbackSquare]
    exact isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge hY F (hdCart i)
  have h₀ : IsCartesianEdge (arrowEndpoint Y 1)
      (arrowVertexEquiv A (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))) := by
    dsimp only [f]
    rw [RelativeHomotopyBoundary.arrowVertexEquiv_postcomp, arrowVertexEquiv_δ_one_arrowTranspose,
      Category.assoc]
    exact hF 0
  have h₁ : IsCartesianEdge (arrowEndpoint Y 1)
      (arrowVertexEquiv A (yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) := by
    dsimp only [f]
    rw [RelativeHomotopyBoundary.arrowVertexEquiv_postcomp, arrowVertexEquiv_δ_zero_arrowTranspose,
      Category.assoc]
    exact hF 1
  have hTop : IsCartesianEdge (arrowEndpoint Y 1)
      (f ≫ (ihom interval).map (arrowEndpoint Y 1)) := by
    dsimp only [f]
    rw [Category.assoc, ← Functor.map_comp, show B ≫ arrowEndpoint Y 1 = p from rfl,
      arrowTranspose_postcompose, hd, arrowTranspose_identityFamily]
    exact hYCart.isCartesianEdge_const _
  have hC := TruncatedCoproductMorphisms.three_faces hYCart f h₀ h₁ hTop
  have hY' : IsCartesianEdge (arrowEndpoint Y 1)
      (d ≫ (ihom interval).map (compactArrowPointCommaSource Y F)) := by
    apply (isCartesianEdge_arrowTranspose_iff _).1
    rw [← arrowTranspose_postcompose]
    change IsCartesianEdge (arrowEndpoint Y 1)
      (arrowTranspose d ≫ (ihom interval).map (compactArrowPointCommaSource Y F))
    have hB : B ≫ arrowEndpoint Y 0 = compactArrowPointCommaSource Y F :=
      indexedArrowPointCommaEval_arrowEndpoint_zero _ _
    rw [← hB, Functor.map_comp, ← Category.assoc]
    exact hC
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  apply (SliceClassification.isPullbackSquare_iff_comp_rightFibration
    (isRightFibration_simplicialOvercategoryProjection (SSet.const F)) _).2
  rw [← uncurry_natural_right, Category.assoc, ← Functor.map_comp]
  exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hY'

/-- Evaluate a Cartesian family of compact comma arrows in the slice over
the fixed target. This is a simplicial map on the actual families, so
restriction of any parameter simplex gives the same evaluated square. -/
def compactCommaArrowToFixedTargetSlice
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    (cartesianEdgeSubcomplex (leftFibrationCotensorProjection (compactArrowPointCommaBase Y F) Δ[1])).toSSet ⟶
      (cartesianEdgeSubcomplex (arrowEndpoint (sliceOver F) 1)).toSSet := by
  let p := compactArrowPointCommaBase Y F
  let b := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (Δ[1] : SSet.{u + 1}))).ι ≫
    pullback.fst ((ihom (Δ[1] : SSet.{u + 1})).map p) (curry (snd Δ[1] Y)) ≫
      (ihom (Δ[1] : SSet.{u + 1})).map (compactArrowPointCommaSlice Y F)
  refine Subcomplex.lift b ?_
  rintro n _ ⟨x, rfl⟩ a
  rw [← SSet.yonedaEquiv_symm_comp, ← Category.assoc]
  exact isCartesianEdge_compactCommaCounitTransport hY F (a ≫ SSet.yonedaEquiv.symm x)

/-- The comparison retains the literal arrow in the fixed target slice. -/
@[reassoc]
theorem compactCommaArrowToFixedTargetSlice_ι
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌) :
    let p := compactArrowPointCommaBase Y F
    compactCommaArrowToFixedTargetSlice hY F ≫ (cartesianEdgeSubcomplex (arrowEndpoint (sliceOver F) 1)).ι =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (Δ[1] : SSet.{u + 1}))).ι ≫
        pullback.fst ((ihom (Δ[1] : SSet.{u + 1})).map p) (curry (snd Δ[1] Y)) ≫
          (ihom (Δ[1] : SSet.{u + 1})).map (compactArrowPointCommaSlice Y F) :=
  Subcomplex.lift_ι _ _

/-- Both endpoint projections give the original endpoint in the fixed
target slice. -/
@[reassoc]
theorem compactCommaArrowToFixedTargetSlice_endpoint
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌)
    (i : Fin 2) :
    let p := compactArrowPointCommaBase Y F
    compactCommaArrowToFixedTargetSlice hY F ≫
      (cartesianEdgeSubcomplex (arrowEndpoint (sliceOver F) 1)).ι ≫ arrowEndpoint (sliceOver F) i =
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p (Δ[1] : SSet.{u + 1}))).ι ≫
        pullback.fst ((ihom (Δ[1] : SSet.{u + 1})).map p) (curry (snd Δ[1] Y)) ≫
          arrowEndpoint (compactArrowPointComma Y F) i ≫ compactArrowPointCommaSlice Y F := by
  intro p
  rw [compactCommaArrowToFixedTargetSlice_ι_assoc,
    LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]

open SliceClassification (homEdge)
open SSet.HomotopyCategory (mk homMk)

set_option backward.isDefEq.respectTransparency false in
/-- Construct the coherent family of product targets from the actual slice
counit at the fixed target. The map to that slice is the specified inverse
image, and the counit square for every base arrow is Cartesian. -/
theorem exists_cartesianTargetCounitSection
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y) (F : Y _⦋0⦌)
    (r : Y ⟶ sliceOver F) (hr : IsQuasicategoryLeftAdjoint (sliceProj F) r) :
    ∃ (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)),
      (∀ U : Y _⦋0⦌, IsUniversalArrowTo (sliceProj F) (homEdge ε U) ∧
        SliceClassification.IsHoProduct (homMk (overVertexEdgeStruct F (r.app (op ⦋0⦌) U))) (homMk (homEdge ε U))) ∧
      ∃ σ : Y ⟶ arrowPointComma F,
        σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h ∧
        σ ≫ arrowPointCommaSlice F = r ∧
        σ ≫ arrowPointCommaBase F = 𝟙 Y ∧
        ∀ u₁ : (Δ[1] : SSet.{u + 1}) ⟶ Y,
          IsCartesianEdge (arrowPointCommaBase F) (u₁ ≫ σ) ∧
            IsCartesianEdge (arrowEndpoint Y 1) (u₁ ≫ σ ≫ arrowPointCommaEval F) := by
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨ε, hε⟩ := hr.exists_isUniversalArrowTo
  let d := horizontalArrowDiagram ε.h
  have hd₀ : d ≫ arrowEndpoint Y 0 = r ≫ sliceProj F :=
    (horizontalArrowDiagram_endpoint_zero ε.h).trans ε.h₀
  have hd₁ : d ≫ arrowEndpoint Y 1 = 𝟙 Y :=
    (horizontalArrowDiagram_endpoint_one ε.h).trans ε.h₁
  let σ : Y ⟶ arrowPointComma F := pullback.lift d r hd₀
  have hσ₀ : σ ≫ arrowPointCommaEval F = d := pullback.lift_fst _ _ _
  have hσ₁ : σ ≫ arrowPointCommaSlice F = r := pullback.lift_snd _ _ _
  have hbase : σ ≫ arrowPointCommaBase F = 𝟙 Y := by
    change σ ≫ arrowPointCommaEval F ≫ arrowEndpoint Y 1 = _
    rw [← Category.assoc, hσ₀, hd₁]
  have hεHo (a : (sliceOver F) _⦋0⦌) (U : Y _⦋0⦌) : Function.Bijective
      (fun g : mk a ⟶ mk (r.app (op ⦋0⦌) U) ↦
        (mapHomotopyCategory (sliceProj F)).map g ≫ homMk (homEdge ε U)) := by
    constructor
    · intro l k hlk
      obtain ⟨l, rfl⟩ := exists_edge_of_homotopyCategory_hom l
      obtain ⟨k, rfl⟩ := exists_edge_of_homotopyCategory_hom k
      exact (hε U).homMk_eq hlk
    · intro l
      obtain ⟨l, rfl⟩ := exists_edge_of_homotopyCategory_hom l
      obtain ⟨k, hk⟩ := (hε U).exists_edge l
      exact ⟨homMk k, hk⟩
  refine ⟨ε, fun U ↦ ⟨hε U, SliceClassification.isHoProduct_structEdge_counit F ε hεHo U⟩,
    σ, hσ₀, hσ₁, hbase, fun u₁ ↦ ?_⟩
  have hCart : IsCartesianEdge (arrowEndpoint Y 1) (u₁ ≫ σ ≫ arrowPointCommaEval F) := by
    rw [hσ₀, ← horizontalArrowDiagram_comp, isCartesianEdge_horizontalArrowDiagram_iff]
    let e := Edge.mk' (SSet.yonedaEquiv u₁)
    have h := SliceClassification.isPullbackSquare_counit_naturality F ε
      (EtaleSliceFibration.isCartesianFibration_targetEval hY)
      (exists_isFinal_of_admitsFiniteColimits_op hY.admitsFiniteColimits_op) hεHo e
    simpa only [e, Edge.mk'_edge, Equiv.symm_apply_apply] using h
  have hEval := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge
    (arrowPointCommaEval F)).1 (isRightFibration_arrowPointCommaEval F)
  exact ⟨isCartesianEdge_comp (arrowPointCommaEval F) (arrowEndpoint Y 1)
    (u₁ ≫ σ) (hEval.2 _) (by simpa only [Category.assoc] using hCart), hCart⟩

end

end HigherToposTheory
