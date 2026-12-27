module

public import HigherToposTheory.Chapter3.CartesianCotensorRestriction
public import HigherToposTheory.Chapter7.CompactArrowPointComma
public import HigherToposTheory.Chapter6.ArrowSquares
public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
public import HigherToposTheory.Chapter6.UniversalArrows
public import HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter6.RelativeHomotopySliceProduct
import all HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter7.ProductFiniteLimits
import all HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CenterBandInversion
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackInversion
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter7.PullbackSquareFibres
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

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

open RelativeHomotopyBoundary (typedSlicePullback typedSlicePullback_iso_of_cartesianSquare)

universe v

/-- The targets of the literal endpoint arrows are the two vertices of the probe. -/
theorem arrowSquare_target_faces {C : SSet.{v}} {U W : C _⦋0⦌} (f : Edge U W)
    {V : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C}
    (hV : V ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge) :
    (arrowEndpoint C 1).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)) = U ∧
    (arrowEndpoint C 1).app (op ⦋0⦌) (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)) = W := by
  constructor
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hV, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Edge.src_eq]
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, hV, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, Edge.tgt_eq]

/-- Present the literal arrow vertex in the join slice over its specified target. -/
def arrowVertexInSliceOfEq {C : SSet.{v}} (w : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌)
    {z : C _⦋0⦌} (h : (arrowEndpoint C 1).app (op ⦋0⦌) w = z) : (sliceOver z) _⦋0⦌ :=
  overcategoryVertex ((arrowVertexEdge w).ofEq rfl h)

/-- The slice chart keeps the domain of the original arrow vertex. -/
theorem sliceProj_arrowVertexInSliceOfEq {C : SSet.{v}} (w : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌)
    {z : C _⦋0⦌} (h : (arrowEndpoint C 1).app (op ⦋0⦌) w = z) :
    (sliceProj z).app (op ⦋0⦌) (arrowVertexInSliceOfEq w h) =
      (arrowEndpoint C 0).app (op ⦋0⦌) w :=
  simplicialOvercategoryProjection_overcategoryVertex ((arrowVertexEdge w).ofEq rfl h)

/-- The structural edge of the slice chart is the original arrow simplex. -/
theorem overVertexEdgeStruct_arrowVertexInSliceOfEq {C : SSet.{v}}
    (w : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌)
    {z : C _⦋0⦌} (h : (arrowEndpoint C 1).app (op ⦋0⦌) w = z) :
    (overVertexEdgeStruct z (arrowVertexInSliceOfEq w h)).edge = (arrowVertexEdge w).edge := by
  rw [arrowVertexInSliceOfEq, overVertexEdgeStruct_overcategoryVertex]
  rfl

/-- The literal two faces of the Cartesian square identify an endpoint
with the pullback of the other, in the slice over the source of the actual probe. -/
theorem probeEndpointSlice_pullback {C : SSet.{v}} [C.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1))
    {U W : C _⦋0⦌} (f : Edge U W)
    (V : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (hCart : IsCartesianEdge (arrowEndpoint C 1) V)
    (hV : V ≫ arrowEndpoint C 1 = SSet.yonedaEquiv.symm f.edge)
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)}
    (hg : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g) :
    Nonempty (mk (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V))
        (arrowSquare_target_faces f hV).1) ≅
      mk ((typedSlicePullback f g).app (op ⦋0⦌)
        (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V))
          (arrowSquare_target_faces f hV).2))) := by
  apply typedSlicePullback_iso_of_cartesianSquare hC f _ _ g hg hCart hV
  · apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl
  · apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl

open LeanFormalizations.Quasicategories (leftCylinderEndpoint curry_arrowEndpoint)

private theorem uncurry_arrowColumn {X : SSet.{v}}
    (d : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj X) (i : Fin 2) :
    leftCylinderEndpoint i Δ[1] ≫ uncurry d = d ≫ arrowEndpoint X i := by
  rw [← curry_arrowEndpoint, curry_uncurry]

/-- Paste the original compact display with the product counit over the same probe.
The prescribed terminal triangle extends to a prism. Its remaining face is a
pullback with the two original domains as its columns. -/
theorem exists_compactEndpointProbePrism
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F)
    (he : IsCartesianEdge (compactArrowPointCommaBase Y F) e)
    (ht : IsCartesianEdge (arrowEndpoint Y 1)
      ((e ≫ compactArrowPointCommaBase Y F) ≫ σ ≫ arrowPointCommaEval F))
    (τ : (Δ[2] : SSet.{v + 1}) ⟶ Y) :
    let u₁ := e ≫ compactArrowPointCommaBase Y F
    let O := uncurry (e ≫ compactArrowPointCommaEval Y F)
    let R := uncurry (u₁ ≫ σ ≫ arrowPointCommaEval F)
    stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.ι₁ ≫ R →
    stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.ι₁ ≫ O →
    ∃ P : (Δ[2] : SSet.{v + 1}) ⊗ Δ[1] ⟶ Y,
      rightSquareInclusion ≫ P = R ∧ outerSquareInclusion ≫ P = O ∧
      SSet.ι₁ ≫ P = τ ∧ IsPullbackSquare (leftSquareInclusion ≫ P) ∧
      leftCylinderEndpoint 0 Δ[1] ≫ leftSquareInclusion ≫ P =
        e ≫ compactArrowPointCommaSlice Y F ≫ sliceProj F ∧
      leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion ≫ P = u₁ ≫ r ≫ sliceProj F ∧
      SSet.ι₁ ≫ leftSquareInclusion ≫ P = stdSimplex.δ (2 : Fin 3) ≫ τ := by
  intro u₁ O R hτ₀ hτ₁
  have hO : IsPullbackSquare O :=
    isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge hY F he
  have hR : IsPullbackSquare R :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 ht
  have hbase : leftCylinderEndpoint 1 Δ[1] ≫ O = leftCylinderEndpoint 1 Δ[1] ≫ R := by
    change leftCylinderEndpoint 1 Δ[1] ≫ uncurry (e ≫ compactArrowPointCommaEval Y F) =
      leftCylinderEndpoint 1 Δ[1] ≫ uncurry (u₁ ≫ σ ≫ arrowPointCommaEval F)
    rw [uncurry_arrowColumn, uncurry_arrowColumn]
    simp only [Category.assoc]
    change u₁ = u₁ ≫ σ ≫ arrowPointCommaBase F
    rw [hb, Category.comp_id]
  obtain ⟨P, hr, ho, hp, hpb⟩ := exists_pullbackPrism_of_triangle O R τ hR hbase hτ₀ hτ₁
  refine ⟨P, hr, ho, hp, hpb.2 hO, ?_, ?_, ?_⟩
  · rw [← Category.assoc, leftEdge_left_outer, Category.assoc, ho]
    change leftCylinderEndpoint 0 Δ[1] ≫ uncurry (e ≫ compactArrowPointCommaEval Y F) = _
    rw [uncurry_arrowColumn, Category.assoc, indexedArrowPointCommaEval_arrowEndpoint_zero]
  · rw [← Category.assoc, sharedPrismColumn, Category.assoc, hr]
    change leftCylinderEndpoint 0 Δ[1] ≫ uncurry (u₁ ≫ σ ≫ arrowPointCommaEval F) = _
    rw [uncurry_arrowColumn]
    simp only [Category.assoc]
    have hq : arrowPointCommaEval F ≫ arrowEndpoint Y 0 =
        arrowPointCommaSlice F ≫ sliceProj F := pullback.condition
    rw [hq, ← Category.assoc σ, hs]
  · rw [← Category.assoc, bottomEdge_left, Category.assoc, hp]

/-- Lift the literal square along a right fibration with its two columns
and terminal row prescribed. -/
theorem exists_liftEndpointProbeSquare
    {X Z : SSet.{v}} (p : X ⟶ Z) (hp : IsRightFibration p)
    (P : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Z)
    (a b c : (Δ[1] : SSet.{v}) ⟶ X)
    (hab : stdSimplex.δ (0 : Fin 2) ≫ a = stdSimplex.δ (1 : Fin 2) ≫ b)
    (hbc : stdSimplex.δ (0 : Fin 2) ≫ b = stdSimplex.δ (0 : Fin 2) ≫ c)
    (ha : a ≫ p = leftCylinderEndpoint 0 Δ[1] ≫ P)
    (hb : b ≫ p = SSet.ι₁ ≫ P)
    (hc : c ≫ p = leftCylinderEndpoint 1 Δ[1] ≫ P) :
    ∃ Q : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X,
      Q ≫ p = P ∧ leftCylinderEndpoint 0 Δ[1] ≫ Q = a ∧
        SSet.ι₁ ≫ Q = b ∧ leftCylinderEndpoint 1 Δ[1] ≫ Q = c := by
  let : InnerFibration p := hp.innerFibration
  obtain ⟨S, hS₂, hS₀, hSp⟩ := exists_triangle_of_innerFibration p hab (squareTriangle 0 ≫ P)
    (by rw [← Category.assoc, squareTriangle_zero_first, ha])
    (by rw [← Category.assoc, squareTriangle_zero_last, hb])
  have hS₁ : (stdSimplex.δ (1 : Fin 3) ≫ S) ≫ p = stdSimplex.δ (1 : Fin 3) ≫ (squareTriangle 1 ≫ P) := by
    rw [Category.assoc, hSp, ← Category.assoc, ← Category.assoc, triangle_diagonal, triangle_diagonal]
  have hcorner : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
      stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  have hSc : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ S) =
      stdSimplex.δ (0 : Fin 2) ≫ c := by
    rw [← Category.assoc, hcorner, Category.assoc, hS₀, hbc]
  have hpc := (isRightFibration_iff_isCartesianFibration_and_isCartesianEdge p).1 hp |>.2 c
  obtain ⟨T, hT₀, hT₁, hTp⟩ := hpc.exists_triangle (stdSimplex.δ (1 : Fin 3) ≫ S) hSc
    (squareTriangle 1 ≫ P) (by rw [← Category.assoc, squareTriangle_one_last, hc]) hS₁.symm
  let Q := isPushout_squareTriangles.desc S T hT₁.symm
  have hQ₀ : squareTriangle 0 ≫ Q = S := isPushout_squareTriangles.inl_desc _ _ _
  have hQ₁ : squareTriangle 1 ≫ Q = T := isPushout_squareTriangles.inr_desc _ _ _
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · apply isPushout_squareTriangles.hom_ext
    · rw [← Category.assoc, hQ₀, hSp]
    · rw [← Category.assoc, hQ₁, hTp]
  · rw [← squareTriangle_zero_first, Category.assoc, hQ₀, hS₂]
  · rw [← squareTriangle_zero_last, Category.assoc, hQ₀, hS₀]
  · rw [← squareTriangle_one_last, Category.assoc, hQ₁, hT₀]

/-- Transport a chosen endpoint map into the product target along the actual
probe, retaining the displayed family, the product counit, and both maps in the
fixed-target slice. -/
theorem exists_compactEndpointProbeSliceSquare
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F)
    (he : IsCartesianEdge (compactArrowPointCommaBase Y F) e)
    (ht : IsCartesianEdge (arrowEndpoint Y 1)
      ((e ≫ compactArrowPointCommaBase Y F) ≫ σ ≫ arrowPointCommaEval F))
    (τ : (Δ[2] : SSet.{v + 1}) ⟶ Y) (w : (Δ[1] : SSet.{v + 1}) ⟶ sliceOver F) :
    let u₁ := e ≫ compactArrowPointCommaBase Y F
    let O := uncurry (e ≫ compactArrowPointCommaEval Y F)
    let R := uncurry (u₁ ≫ σ ≫ arrowPointCommaEval F)
    let a := e ≫ compactArrowPointCommaSlice Y F
    let c := u₁ ≫ r
    stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.ι₁ ≫ R →
    stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.ι₁ ≫ O →
    stdSimplex.δ (2 : Fin 3) ≫ τ = w ≫ sliceProj F →
    stdSimplex.δ (1 : Fin 2) ≫ w = stdSimplex.δ (0 : Fin 2) ≫ a →
    stdSimplex.δ (0 : Fin 2) ≫ w = stdSimplex.δ (0 : Fin 2) ≫ c →
    ∃ (P : (Δ[2] : SSet.{v + 1}) ⊗ Δ[1] ⟶ Y)
      (Q : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ sliceOver F),
      rightSquareInclusion ≫ P = R ∧ outerSquareInclusion ≫ P = O ∧
      SSet.ι₁ ≫ P = τ ∧ Q ≫ sliceProj F = leftSquareInclusion ≫ P ∧
      IsPullbackSquare Q ∧ leftCylinderEndpoint 0 Δ[1] ≫ Q = a ∧
      leftCylinderEndpoint 1 Δ[1] ≫ Q = c ∧ SSet.ι₁ ≫ Q = w := by
  intro u₁ O R a c hτ₀ hτ₁ hτ₂ hw₀ hw₁
  obtain ⟨P, hr, ho, hp, hleft, ha, hc, hw⟩ :=
    exists_compactEndpointProbePrism hY F r σ hs hb e he ht τ hτ₀ hτ₁
  have hF : IsRightFibration (sliceProj F) := isRightFibration_simplicialOvercategoryProjection _
  obtain ⟨Q, hQ, hQa, hQw, hQc⟩ :=
    exists_liftEndpointProbeSquare (sliceProj F) hF (leftSquareInclusion ≫ P)
      a w c hw₀.symm hw₁ ha.symm (hw.trans hτ₂).symm hc.symm
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  have hQpb : IsPullbackSquare Q :=
    (SliceClassification.isPullbackSquare_iff_comp_rightFibration hF Q).2 (hQ.symm ▸ hleft)
  exact ⟨P, Q, hr, ho, hp, hQ, hQpb, hQa, hQc, hQw⟩

open SliceClassification (isSquareWithSides_homotopy)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)

private theorem uncurry_terminalRow {X : SSet.{v}}
    (d : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj X) :
    SSet.ι₁ ≫ uncurry d = arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d)) := by
  rw [arrowVertexEquiv_δ_comp, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  rfl

private theorem arrowDiagram_counit_terminalRow {Y : SSet.{v}}
    {Z : SSet.{v}} (L : Z ⟶ Y) (r : Y ⟶ Z)
    (ε : SSet.Homotopy (r ≫ L) (𝟙 Y)) (u₁ : (Δ[1] : SSet.{v}) ⟶ Y) :
    SSet.ι₁ ≫ uncurry (u₁ ≫ horizontalArrowDiagram ε.h) =
      SSet.yonedaEquiv.symm (homEdge ε (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u₁))).edge := by
  let f := Edge.mk' (SSet.yonedaEquiv u₁)
  have hf : SSet.yonedaEquiv.symm f.edge = u₁ := Equiv.symm_apply_apply _ _
  have ht : Y.δ (0 : Fin 2) (SSet.yonedaEquiv u₁) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u₁) :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have h := (isSquareWithSides_homotopy ε f).swap.right.symm
  rw [hf] at h
  rw [ht] at h
  let P : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ Y := (u₁ ▷ (Δ[1] : SSet.{v})) ≫ ε.h
  have hP : uncurry (horizontalArrowDiagram P) = (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ P := by
    calc
      _ = (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫
          uncurry (horizontalArrowDiagram P) := (SymmetricCategory.symmetry_assoc _ _ _).symm
      _ = _ := congrArg (fun t ↦ (β_ (Δ[1] : SSet.{v}) Δ[1]).hom ≫ t)
        (uncurry_horizontalArrowDiagram P)
  rw [← horizontalArrowDiagram_comp]
  change SSet.ι₁ ≫ uncurry (horizontalArrowDiagram P) = _
  rw [hP]
  exact h

/-- Transpose the actual terminal display through the universal target counit.
The resulting triangle has the literal compact display and counit as its other two sides. -/
theorem exists_compactEndpointCounitTriangle
    {Y : SSet.{v + 1}} [Y.Quasicategory] (F : Y _⦋0⦌)
    (r : Y ⟶ sliceOver F) (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y))
    (hε : ∀ W : Y _⦋0⦌, IsUniversalArrowTo (sliceProj F) (homEdge ε W))
    (e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F) :
    let u₁ := e ≫ compactArrowPointCommaBase Y F
    let a := e ≫ compactArrowPointCommaSlice Y F
    let c := u₁ ≫ r
    ∃ (τ : (Δ[2] : SSet.{v + 1}) ⟶ Y) (w : (Δ[1] : SSet.{v + 1}) ⟶ sliceOver F),
      stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.ι₁ ≫ uncurry (u₁ ≫ horizontalArrowDiagram ε.h) ∧
      stdSimplex.δ (1 : Fin 3) ≫ τ = SSet.ι₁ ≫ uncurry (e ≫ compactArrowPointCommaEval Y F) ∧
      stdSimplex.δ (2 : Fin 3) ≫ τ = w ≫ sliceProj F ∧
      stdSimplex.δ (1 : Fin 2) ≫ w = stdSimplex.δ (0 : Fin 2) ≫ a ∧
      stdSimplex.δ (0 : Fin 2) ≫ w = stdSimplex.δ (0 : Fin 2) ≫ c := by
  intro u₁ a c
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  let x := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)
  let W := (compactArrowPointCommaBase Y F).app (op ⦋0⦌) x
  let z := (compactArrowPointCommaSlice Y F).app (op ⦋0⦌) x
  let A := (compactArrowPointCommaEval Y F).app (op ⦋0⦌) x
  have hA : (arrowEndpoint Y 0).app (op ⦋0⦌) A = (sliceProj F).app (op ⦋0⦌) z :=
    ConcreteCategory.congr_hom (congr_app (indexedArrowPointCommaEval_arrowEndpoint_zero
      (etaleLocallyConstantCompactArrows Y) F) (op ⦋0⦌)) x
  let aW : Edge ((sliceProj F).app (op ⦋0⦌) z) W := (arrowVertexEdge A).ofEq hA rfl
  obtain ⟨bW, hb⟩ := (hε W).exists_edge aW
  obtain ⟨tri⟩ := compStruct_of_homMk_comp_eq hb
  let w := SSet.yonedaEquiv.symm bW.edge
  let τ := SSet.yonedaEquiv.symm tri.simplex
  have hW : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ u₁) = W := by
    dsimp only [u₁, W, x]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  refine ⟨τ, w, ?_, ?_, ?_, ?_, ?_⟩
  · change stdSimplex.δ (0 : Fin 3) ≫ SSet.yonedaEquiv.symm tri.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, tri.d₀, arrowDiagram_counit_terminalRow, hW]
  · change stdSimplex.δ (1 : Fin 3) ≫ SSet.yonedaEquiv.symm tri.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, tri.d₁, uncurry_terminalRow, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv.symm (arrowVertexEdge A).edge = arrowVertexEquiv Y A
    rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  · change stdSimplex.δ (2 : Fin 3) ≫ SSet.yonedaEquiv.symm tri.simplex = _
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, tri.d₂, SSet.yonedaEquiv_symm_comp]
    rfl
  · change stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm bW.edge =
      stdSimplex.δ (0 : Fin 2) ≫ a
    rw [bW.δ_one_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [a, z, x]
    rw [← Category.assoc]
    exact (SSet.yonedaEquiv_comp _ _).symm
  · change stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm bW.edge =
      stdSimplex.δ (0 : Fin 2) ≫ c
    rw [bW.δ_zero_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [c]
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hW]
    rfl

/-- The target counit gives a common product target for every actual probe.
The factorization at the terminal endpoint transports to a pullback square
in the fixed-target slice, and the ambient prism retains the original base. -/
theorem exists_compactEndpointCounitPullbackSquare
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (hr : IsQuasicategoryLeftAdjoint (sliceProj F) r) :
    ∃ (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)),
      (∀ W : Y _⦋0⦌, IsUniversalArrowTo (sliceProj F) (homEdge ε W)) ∧
      ∀ (e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F),
      IsCartesianEdge (compactArrowPointCommaBase Y F) e →
      let u₁ := e ≫ compactArrowPointCommaBase Y F
      ∃ (P : (Δ[2] : SSet.{v + 1}) ⊗ Δ[1] ⟶ Y)
        (Q : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ sliceOver F),
        rightSquareInclusion ≫ P = uncurry (u₁ ≫ horizontalArrowDiagram ε.h) ∧
        outerSquareInclusion ≫ P = uncurry (e ≫ compactArrowPointCommaEval Y F) ∧
        Q ≫ sliceProj F = leftSquareInclusion ≫ P ∧
        IsPullbackSquare Q ∧
        leftCylinderEndpoint 0 Δ[1] ≫ Q = e ≫ compactArrowPointCommaSlice Y F ∧
        leftCylinderEndpoint 1 Δ[1] ≫ Q = u₁ ≫ r := by
  obtain ⟨ε, hε, σ, hσ, hs, hb, hcart⟩ := exists_cartesianTargetCounitSection hY F r hr
  have hUniversal (W : Y _⦋0⦌) : IsUniversalArrowTo (sliceProj F) (homEdge ε W) := (hε W).1
  refine ⟨ε, hUniversal, fun e he ↦ ?_⟩
  let u₁ := e ≫ compactArrowPointCommaBase Y F
  obtain ⟨τ, w, hτ₀, hτ₁, hτ₂, hw₀, hw₁⟩ :=
    exists_compactEndpointCounitTriangle F r ε hUniversal e
  have hR : u₁ ≫ σ ≫ arrowPointCommaEval F = u₁ ≫ horizontalArrowDiagram ε.h :=
    congrArg (u₁ ≫ ·) hσ
  obtain ⟨P, Q, hpR, hpO, _, hQ, hQpb, ha, hc, _⟩ :=
    exists_compactEndpointProbeSliceSquare hY F r σ hs hb e he (hcart u₁).2 τ w
      (by rw [hR]; exact hτ₀) hτ₁ hτ₂ hw₀ hw₁
  exact ⟨P, Q, hpR.trans (congrArg uncurry hR), hpO, hQ, hQpb, ha, hc⟩

end

end HigherToposTheory
