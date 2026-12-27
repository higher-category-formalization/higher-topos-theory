module

public import HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
import all HigherToposTheory.Chapter7.CompactArrowCommaCounitTransport
import all HigherToposTheory.Chapter7.CompactArrowPointComma
import all HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import all HigherToposTheory.Chapter6.UniversalArrows
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.ZeroToposDisjointCoproducts
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import all HigherToposTheory.Chapter6.TruncatedCoproductMorphisms
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherToposTheory.Chapter2.CartesianMappingFibers
public import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import all HigherToposTheory.Chapter7.IndexedArrowPointComma
import HigherToposTheory.Chapter6.SlicePresentability
import all HigherToposTheory.Chapter5.FactorizationLocalization
import all HigherToposTheory.Chapter5.OrdinaryNerveAdjunction
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.PullbackSquareProducts
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CenterPullbackInversion
import all HigherToposTheory.Chapter6.ArrowPullbacks

/-!
# The coherent target chart for compact comma endpoints

The actual target counit is final in each strict comma fiber.
A single section homotopy takes the original display to that target family
over the same base and presents its arrow in the fixed-target slice.
-/

public section

open CategoryTheory Limits MorphismProperty CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

open RelativeHomotopyBoundary
private def arrowsIntoToStrictTarget {C D : SSet.{v}} (g : C ⟶ D) (W : D _⦋0⦌) :
    arrowsInto g W ⟶ pullback (fixedTargetSource (SSet.const W)) g := by
  let j := (simplicialOvercategoryIsoShared (SSet.const W)).inv ≫
    overcategoryToFixedTargetArrowFiber (SSet.const W)
  have hj : j ≫ fixedTargetSource (SSet.const W) = leftJoinExtensionsProjection (SSet.const W) := by
    rw [Category.assoc]
    change _ ≫ (overcategoryToFixedTargetArrowFiber _ ≫
      pullback.fst (arrowEndpoint D 1) (SSet.const W) ≫ arrowEndpoint D 0) = _
    rw [overcategoryToFixedTargetArrowFiber_source]
    rw [← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  exact pullback.lift (pullback.fst _ _ ≫ j) (pullback.snd _ _)
    (by rw [Category.assoc, hj, pullback.condition])

private theorem categoricalEquivalences_arrowsIntoToStrictTarget {C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (g : C ⟶ D) (W : D _⦋0⦌) :
    categoricalEquivalences (arrowsIntoToStrictTarget g W) := by
  let b := SSet.const (X := (Δ[0] : SSet.{v})) W
  let j := (simplicialOvercategoryIsoShared b).inv ≫ overcategoryToFixedTargetArrowFiber b
  have hj : j ≫ fixedTargetSource b = leftJoinExtensionsProjection b := by
    rw [Category.assoc]
    change _ ≫ (overcategoryToFixedTargetArrowFiber b ≫
      pullback.fst (arrowEndpoint D 1) b ≫ arrowEndpoint D 0) = _
    rw [overcategoryToFixedTargetArrowFiber_source]
    rw [← simplicialOvercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  have hj' : categoricalEquivalences j :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences.of_isIso _) (categoricalEquivalences_overcategoryToFixedTargetArrowFiber _)
  let q := fixedTargetSource b
  let p := leftJoinExtensionsProjection b
  have hp : IsRightFibration p :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations_leftJoinExtensionsProjection _)
  have hq : IsRightFibration q := IntervalCorrespondence.isRightFibration_fixedTargetSource b
  let : InnerFibration p := hp.innerFibration
  let : InnerFibration q := hq.innerFibration
  let : (fixedTargetArrowFiber b).Quasicategory := quasicategory_of_innerFibration q
  let : (leftJoinExtensions b).Quasicategory := quasicategory_of_innerFibration p
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback p g).flip (IsPullback.of_hasPullback q g).flip
    hp.isCartesianFibration.quasicategoryIsofibrations hq.isCartesianFibration.quasicategoryIsofibrations
    (by simp) (by rw [Category.comp_id, hj])
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hj'
    ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm)
    (pullback.lift_fst _ _ _)

private theorem arrowsIntoToStrictTarget_arrow {C D : SSet.{v}} (g : C ⟶ D)
    {W : D _⦋0⦌} {x : C _⦋0⦌} (f : Edge (g.app (op ⦋0⦌) x) W) :
    arrowVertexEquiv D (SSet.yonedaEquiv (SSet.const (arrowsIntoVertex g f) ≫
      arrowsIntoToStrictTarget g W ≫ pullback.fst _ _ ≫ pullback.fst _ _)) =
        SSet.yonedaEquiv.symm f.edge := by
  have hj : arrowsIntoToStrictTarget g W ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared (SSet.const W)).inv ≫
        overcategoryToFixedTargetArrowFiber (SSet.const W) := pullback.lift_fst _ _ _
  rw [← Category.assoc (arrowsIntoToStrictTarget g W), hj]
  simp only [Category.assoc]
  rw [← Category.assoc (SSet.const (arrowsIntoVertex g f)), SSet.const_comp, arrowsIntoVertex_fst,
    ← Category.assoc (SSet.const (sharedOvercategoryVertex f)), SSet.const_comp, sharedVertex_eq_inv]
  exact fixedTarget_arrow f

open HigherToposTheory.SliceClassification (sliceProj sliceOver homEdge homotopyPrecomp)

private theorem exists_arrowPointCommaProbeFiberIso {Y : SSet.{v + 1}} (F W : Y _⦋0⦌) :
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) W
    let p := arrowPointCommaBase F
    let L := sliceProj F
    ∃ I : pullback p b ≅ pullback (fixedTargetSource b) L,
      I.hom ≫ pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Y 1) b =
        pullback.fst p b ≫ arrowPointCommaEval F ∧
      I.hom ≫ pullback.snd _ _ = pullback.fst p b ≫ arrowPointCommaSlice F := by
  intro b p L
  let l : pullback p b ⟶ fixedTargetArrowFiber b :=
    pullback.lift (pullback.fst _ _ ≫ arrowPointCommaEval F) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hl₁ : l ≫ pullback.fst (arrowEndpoint Y 1) b =
      pullback.fst p b ≫ arrowPointCommaEval F := pullback.lift_fst _ _ _
  have hl₂ : l ≫ pullback.snd (arrowEndpoint Y 1) b =
      pullback.snd p b := pullback.lift_snd _ _ _
  have hl : IsPullback (pullback.fst p b) l (arrowPointCommaEval F) (pullback.fst _ _) :=
    IsPullback.of_bot (by rw [hl₂]; exact IsPullback.of_hasPullback p b)
      hl₁.symm (IsPullback.of_hasPullback (arrowEndpoint Y 1) b)
  have H := (hl.paste_horiz (IsPullback.of_hasPullback (arrowEndpoint Y 0) L).flip).flip
  refine ⟨H.isoPullback, ?_, H.isoPullback_hom_snd⟩
  rw [H.isoPullback_hom_fst_assoc, hl₁]

private theorem arrowsIntoToStrictTarget_snd {C D : SSet.{v}} (g : C ⟶ D) (W : D _⦋0⦌) :
    arrowsIntoToStrictTarget g W ≫ pullback.snd _ _ = arrowsIntoProjection g W :=
  pullback.lift_snd _ _ _

private theorem arrowVertexEquiv_const_horizontalArrowDiagram {Y Z : SSet.{v}}
    (L : Z ⟶ Y) (r : Y ⟶ Z) (ε : SSet.Homotopy (r ≫ L) (𝟙 Y)) (W : Y _⦋0⦌) :
    arrowVertexEquiv Y (SSet.yonedaEquiv (SSet.const W ≫ horizontalArrowDiagram ε.h)) =
      SSet.yonedaEquiv.symm (homEdge ε W).edge := by
  have H := arrowDiagram_counit_terminalRow L r ε (SSet.const (X := Δ[1]) W)
  rw [uncurry_terminalRow, ← Category.assoc, SSet.comp_const, SSet.yonedaEquiv_const] at H
  exact H

/-- The actual target counit is a final point of the strict comma fiber. -/
theorem isFiberFinal_targetCounitVertex
    {Y : SSet.{v + 1}} [Y.Quasicategory] (F W : Y _⦋0⦌)
    (r : Y ⟶ sliceOver F) (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y))
    (hε : IsUniversalArrowTo (sliceProj F) (homEdge ε W))
    (σ : Y ⟶ arrowPointComma F)
    (hσ : σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h)
    (hs : σ ≫ arrowPointCommaSlice F = r)
    (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y) :
    IsFiberFinal (arrowPointCommaBase F) (σ.app (op ⦋0⦌) W) := by
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  let L := sliceProj F
  let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) W
  let p := arrowPointCommaBase F
  let y := σ.app (op ⦋0⦌) W
  have hy : p.app (op ⦋0⦌) y = W :=
    ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) W
  let w := strictFiberVertex p y hy
  let z := arrowsIntoVertex L (homEdge ε W)
  obtain ⟨I, hI₁, hI₂⟩ := exists_arrowPointCommaProbeFiberIso F W
  let j := arrowsIntoToStrictTarget L W
  let m := j ≫ I.inv
  have mcat : categoricalEquivalences m :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_arrowsIntoToStrictTarget L W)
      (categoricalEquivalences.of_isIso _)
  have hv : IsFinal _ z := (isUniversalArrowTo_iff_isFinal L _).1 hε
  let : (arrowsInto L W).Quasicategory := quasicategory_arrowsInto L W
  let : InnerFibration p := ⟨((isCocartesianFibration_iff_shared _).1
    (isCocartesianFibration_arrowPointCommaBase F)).1⟩
  let : InnerFibration (pullback.snd p b) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback p b)
      ((innerFibration_iff _).1 inferInstance))
  let : (pullback p b).Quasicategory := quasicategory_of_innerFibration (pullback.snd p b)
  have hwF := (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences mcat z).1 hv
  have hproj : (pullback.fst p b).app (op ⦋0⦌) w = y := strictFiberVertex_fst p y hy
  have hwm : m.app (op ⦋0⦌) z = w := by
    have hm : (j.app (op ⦋0⦌) z) = I.hom.app (op ⦋0⦌) w := by
      apply_fun SSet.yonedaEquiv.symm using SSet.yonedaEquiv.symm.injective
      simp only [← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · apply SSet.yonedaEquiv.injective
          apply (arrowVertexEquiv Y).injective
          simp only [Category.assoc]
          change _ = arrowVertexEquiv Y (SSet.yonedaEquiv
            (SSet.const w ≫ (I.hom ≫ pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Y 1) b)))
          rw [hI₁, ← Category.assoc (SSet.const w), SSet.const_comp w (pullback.fst p b), hproj]
          change _ = arrowVertexEquiv Y (SSet.yonedaEquiv
            (SSet.const (σ.app (op ⦋0⦌) W) ≫ arrowPointCommaEval F))
          rw [← SSet.const_comp W σ, Category.assoc, hσ]
          exact (arrowsIntoToStrictTarget_arrow L (homEdge ε W)).trans
            (arrowVertexEquiv_const_horizontalArrowDiagram L r ε W).symm
        · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp only [Category.assoc]
        change SSet.const z ≫ j ≫ pullback.snd _ _ = SSet.const w ≫ I.hom ≫ pullback.snd _ _
        rw [arrowsIntoToStrictTarget_snd, hI₂, SSet.const_comp, arrowsIntoVertex_projection,
          ← Category.assoc (SSet.const w), SSet.const_comp w (pullback.fst p b), hproj]
        change _ = SSet.const (σ.app (op ⦋0⦌) W) ≫ arrowPointCommaSlice F
        rw [← SSet.const_comp W σ, Category.assoc, hs, SSet.const_comp]
        rfl
    change I.inv.app (op ⦋0⦌) (j.app (op ⦋0⦌) z) = w
    rw [hm]
    exact ConcreteCategory.congr_hom (congr_app I.hom_inv_id (op ⦋0⦌)) w
  apply (isFiberFinal_iff p hy).2
  change IsFinal _ w
  rwa [← hwm]

private theorem whiskerLeft_probeSource (K : SSet.{v}) :
    K ◁ stdSimplex.δ (1 : Fin 2) = fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]

private theorem whiskerLeft_probeTarget (K : SSet.{v}) :
    K ◁ stdSimplex.δ (0 : Fin 2) = fst K (Δ[0] : SSet.{v}) ≫ SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]

/-- A fiber-final section receives a coherent map from the original
section whose whole cylinder is over the original base diagram. -/
private theorem exists_homotopyOver_fiberFinalSection {K X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : K ⟶ S) (a c : K ⟶ X)
    (ha : a ≫ p = b) (hc : c ≫ p = b)
    (hFin : ∀ k : K _⦋0⦌, IsFiberFinal p (c.app (op ⦋0⦌) k)) :
    ∃ H : SSet.Homotopy a c, H.h ≫ p = fst K (Δ[1] : SSet.{v}) ≫ b := by
  let v₀ := sectionOverPoint p b a ha
  let v₁ := sectionOverPoint p b c hc
  have hf : IsFinal _ (SSet.yonedaEquiv v₁) := isFinal_sectionOverPoint hp b c hc hFin
  obtain ⟨e, he₁, he₀⟩ := hf.exists_hom (SSet.yonedaEquiv v₀)
  let z := SSet.yonedaEquiv.symm e
  let f := sectionSpaceHomEquiv p b (Δ[1] : SSet.{v}) z
  have hz₀ : stdSimplex.δ (1 : Fin 2) ≫ z = v₀ := by
    apply SSet.yonedaEquiv.injective
    simpa only [z, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using he₁
  have hz₁ : stdSimplex.δ (0 : Fin 2) ≫ z = v₁ := by
    apply SSet.yonedaEquiv.injective
    simpa only [z, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply] using he₀
  have h₀ : SSet.ι₀ ≫ f.val = a := by
    have h : fst K (Δ[0] : SSet.{v}) ≫ (SSet.ι₀ ≫ f.val) = fst K Δ[0] ≫ a := by
      rw [← Category.assoc, ← whiskerLeft_probeSource, ← sectionSpaceHomEquiv_comp_parameter,
        hz₀, sectionOverPoint_family]
    have : Epi (fst K (Δ[0] : SSet.{v})) := by
      exact epi_of_epi_fac (lift_fst (𝟙 K) (stdSimplex.isTerminalObj₀.from K))
    exact (cancel_epi (fst K (Δ[0] : SSet.{v}))).1 h
  have h₁ : SSet.ι₁ ≫ f.val = c := by
    have h : fst K (Δ[0] : SSet.{v}) ≫ (SSet.ι₁ ≫ f.val) = fst K Δ[0] ≫ c := by
      rw [← Category.assoc, ← whiskerLeft_probeTarget, ← sectionSpaceHomEquiv_comp_parameter,
        hz₁, sectionOverPoint_family]
    have : Epi (fst K (Δ[0] : SSet.{v})) :=
      epi_of_epi_fac (lift_fst (𝟙 K) (stdSimplex.isTerminalObj₀.from K))
    exact (cancel_epi (fst K (Δ[0] : SSet.{v}))).1 h
  refine ⟨⟨f.val, h₀, h₁, ?_⟩, f.property⟩
  exact ((SSet.Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

private abbrev probeInterval : SSet.{u + 1} := Δ[1]

private theorem horizontalArrowDiagram_postcomp {B X Z : SSet.{u + 1}} (P : B ⊗ probeInterval ⟶ X)
    (q : X ⟶ Z) :
    horizontalArrowDiagram (P ≫ q) = horizontalArrowDiagram P ≫ (ihom probeInterval).map q := by
  apply uncurry_injective
  simp only [horizontalArrowDiagram, uncurry_natural_right, uncurry_curry, Category.assoc]

private theorem targetChart_cartesian
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) {a b : probeInterval ⟶ arrowPointComma F}
    (H : SSet.Homotopy a b)
    (hbase : H.h ≫ arrowPointCommaBase F = fst probeInterval probeInterval ≫ a ≫ arrowPointCommaBase F)
    (ha : IsCartesianEdge (arrowEndpoint Y 1) (a ≫ arrowPointCommaEval F))
    (hb : IsCartesianEdge (arrowEndpoint Y 1) (b ≫ arrowPointCommaEval F)) :
    IsCartesianEdge (arrowEndpoint (sliceOver F) 1)
      (horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F)) := by
  let E := arrowPointComma F
  let d := horizontalArrowDiagram H.h
  let f := arrowTranspose d ≫ (ihom probeInterval).map (arrowPointCommaEval F)
  let hp := EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hd₀ : d ≫ arrowEndpoint E 0 = a :=
    (horizontalArrowDiagram_endpoint_zero H.h).trans H.h₀
  have hd₁ : d ≫ arrowEndpoint E 1 = b :=
    (horizontalArrowDiagram_endpoint_one H.h).trans H.h₁
  have h₀ : IsCartesianEdge (arrowEndpoint Y 1)
      (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ f))) := by
    dsimp only [f]
    rw [RelativeHomotopyBoundary.arrowVertexEquiv_postcomp, arrowVertexEquiv_δ_one_arrowTranspose, hd₀]
    exact ha
  have h₁ : IsCartesianEdge (arrowEndpoint Y 1)
      (arrowVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f))) := by
    dsimp only [f]
    rw [RelativeHomotopyBoundary.arrowVertexEquiv_postcomp, arrowVertexEquiv_δ_zero_arrowTranspose, hd₁]
    exact hb
  have hd : d ≫ (ihom probeInterval).map (arrowPointCommaBase F) =
      curry (snd probeInterval probeInterval ≫ a ≫ arrowPointCommaBase F) := by
    rw [← horizontalArrowDiagram_postcomp, hbase]
    simp only [horizontalArrowDiagram, braiding_hom_fst_assoc]
  have hTop : IsCartesianEdge (arrowEndpoint Y 1) (f ≫ (ihom probeInterval).map (arrowEndpoint Y 1)) := by
    dsimp only [f]
    rw [Category.assoc, ← Functor.map_comp, show arrowPointCommaEval F ≫ arrowEndpoint Y 1 =
      arrowPointCommaBase F from rfl, arrowTranspose_postcompose, hd,
      show curry (snd probeInterval probeInterval ≫ a ≫ arrowPointCommaBase F) =
        curry (snd probeInterval probeInterval ≫ (a ≫ arrowPointCommaBase F)) from rfl, arrowTranspose_identityFamily]
    exact hp.isCartesianEdge_const _
  have hC := TruncatedCoproductMorphisms.three_faces hp f h₀ h₁ hTop
  have hsource : arrowPointCommaEval F ≫ arrowEndpoint Y 0 =
      arrowPointCommaSlice F ≫ sliceProj F := pullback.condition
  have hY' : IsCartesianEdge (arrowEndpoint Y 1)
      (d ≫ (ihom probeInterval).map (arrowPointCommaSlice F ≫ sliceProj F)) := by
    apply (isCartesianEdge_arrowTranspose_iff _).1
    rw [← arrowTranspose_postcompose, ← hsource, Functor.map_comp, ← Category.assoc]
    exact hC
  let : (sliceOver F).Quasicategory := quasicategory_simplicialOvercategory _
  rw [isCartesianEdge_arrowTarget_iff_isPullbackSquare]
  apply (SliceClassification.isPullbackSquare_iff_comp_rightFibration
    (isRightFibration_simplicialOvercategoryProjection (SSet.const F)) _).2
  rw [← uncurry_natural_right, ← horizontalArrowDiagram_postcomp, Category.assoc,
    horizontalArrowDiagram_postcomp]
  exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hY'

/-- A single target chart uses the actual target counit at every base
diagram. The homotopy is over the original base, the chart retains both
projections, and Cartesian display squares map to Cartesian slice squares. -/
theorem exists_arrowPointCommaTargetChart
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (hr : IsQuasicategoryLeftAdjoint (sliceProj F) r) :
    let E := arrowPointComma F
    let p := arrowPointCommaBase F
    let Z := sliceOver F
    ∃ (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)) (σ : Y ⟶ E),
      (∀ U : Y _⦋0⦌, IsUniversalArrowTo (sliceProj F) (homEdge ε U)) ∧
      σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h ∧ σ ≫ p = 𝟙 Y ∧
      ∃ H : SSet.Homotopy (𝟙 E) (p ≫ σ),
        H.h ≫ p = fst E (Δ[1] : SSet.{u + 1}) ≫ p ∧
        let j := horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F)
        j ≫ arrowEndpoint Z 0 = arrowPointCommaSlice F ∧
        j ≫ arrowEndpoint Z 1 = p ≫ r ∧
        ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ E, IsCartesianEdge (arrowEndpoint Y 1) (e ≫ arrowPointCommaEval F) →
          IsCartesianEdge (arrowEndpoint Z 1) (e ≫ j) := by
  intro E p Z
  obtain ⟨ε, hε, σ, hσ, hs, hb, hcart⟩ := exists_cartesianTargetCounitSection hY F r hr
  have hUniversal (U : Y _⦋0⦌) : IsUniversalArrowTo (sliceProj F) (homEdge ε U) := (hε U).1
  have hFin (x : E _⦋0⦌) : IsFiberFinal p ((p ≫ σ).app (op ⦋0⦌) x) :=
    isFiberFinal_targetCounitVertex F (p.app (op ⦋0⦌) x) r ε (hUniversal _) σ hσ hs hb
  obtain ⟨H, hH⟩ := exists_homotopyOver_fiberFinalSection
    (isCocartesianFibration_arrowPointCommaBase F) p (𝟙 E) (p ≫ σ)
    (Category.id_comp _) (by rw [Category.assoc, hb, Category.comp_id]) hFin
  refine ⟨ε, σ, hUniversal, hσ, hb, H, hH, ?_, ?_, fun e he ↦ ?_⟩
  · rw [horizontalArrowDiagram_endpoint_zero, ← Category.assoc, H.h₀, Category.id_comp]
  · rw [horizontalArrowDiagram_endpoint_one, ← Category.assoc, H.h₁, Category.assoc, hs]
  · let H' := homotopyPrecomp e H
    have hH' : H'.h ≫ p = fst (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ≫ (e ≫ 𝟙 E) ≫ p := by
      change (e ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h ≫ p = _
      rw [hH, whiskerRight_fst_assoc, Category.comp_id]
    have he' : IsCartesianEdge (arrowEndpoint Y 1) ((e ≫ 𝟙 E) ≫ arrowPointCommaEval F) := by
      rwa [Category.comp_id]
    have hc' : IsCartesianEdge (arrowEndpoint Y 1) ((e ≫ p ≫ σ) ≫ arrowPointCommaEval F) := by
      simpa only [Category.assoc] using (hcart (e ≫ p)).2
    have h := targetChart_cartesian hY F H' hH' he' hc'
    change IsCartesianEdge (arrowEndpoint Z 1)
      (horizontalArrowDiagram (((e ▷ (Δ[1] : SSet.{u + 1})) ≫ H.h) ≫ arrowPointCommaSlice F)) at h
    rw [Category.assoc, horizontalArrowDiagram_comp] at h
    exact h

private theorem homotopyStrictFiberConstant
    {X S : SSet.{v}} (p : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S)
    (H : SSet.Homotopy (𝟙 X) (p ≫ σ))
    (hH : H.h ≫ p = fst X (Δ[1] : SSet.{v}) ≫ p)
    (U : S _⦋0⦌) :
    let b := SSet.const (X := (Δ[0] : SSet.{v})) U
    let D := pullback p b
    let w := strictFiberVertex p (σ.app (op ⦋0⦌) U)
      (ConcreteCategory.congr_hom (congr_app hσ (op ⦋0⦌)) U)
    ∃ K : SSet.Homotopy (𝟙 D) (SSet.const w),
      K.h ≫ pullback.fst p b = (pullback.fst p b ▷ (Δ[1] : SSet.{v})) ≫ H.h := by
  intro b D w
  let l := pullback.fst p b
  let F := (l ▷ (Δ[1] : SSet.{v})) ≫ H.h
  let K : D ⊗ (Δ[1] : SSet.{v}) ⟶ D :=
    pullback.lift F (fst _ _ ≫ pullback.snd p b) (by
      dsimp only [F]
      rw [Category.assoc, hH, whiskerRight_fst_assoc,
        show l ≫ p = pullback.snd p b ≫ b from pullback.condition, Category.assoc])
  have hf : K ≫ l = F := pullback.lift_fst _ _ _
  have h₀ : SSet.ι₀ ≫ K = 𝟙 D := by
    apply pullback.hom_ext
    · change (SSet.ι₀ ≫ K) ≫ l = _
      rw [Category.assoc, hf, SSet.ι₀_comp_assoc, H.h₀, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h₁ : SSet.ι₁ ≫ K = SSet.const w := by
    apply pullback.hom_ext
    · change (SSet.ι₁ ≫ K) ≫ l = _
      rw [Category.assoc, hf, SSet.ι₁_comp_assoc, H.h₁, ← Category.assoc l, pullback.condition, SSet.const_comp]
      rw [SSet.comp_const, SSet.const_comp, strictFiberVertex_fst]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  refine ⟨⟨K, h₀, h₁, ?_⟩, hf⟩
  exact ((SSet.Subcomplex.isInitialBot (X := D)).isInitialObj (tensorRight (Δ[1] : SSet.{v}))).hom_ext _ _

private theorem categoricalEquivalences_fixedTargetSource_of_isFinal
    {X : SSet.{v}} [X.Quasicategory] (z : X _⦋0⦌) (hz : IsFinal X z) :
    categoricalEquivalences (fixedTargetSource (SSet.const z)) := by
  let b := SSet.const (X := (Δ[0] : SSet.{v})) z
  apply categoricalEquivalences.of_precomp (overcategoryToFixedTargetArrowFiber b) (fixedTargetSource b)
    (categoricalEquivalences_overcategoryToFixedTargetArrowFiber b)
  change categoricalEquivalences
    (overcategoryToFixedTargetArrowFiber b ≫ pullback.fst (arrowEndpoint X 1) b ≫ arrowEndpoint X 0)
  rw [overcategoryToFixedTargetArrowFiber_source]
  exact categoricalEquivalences_simplicialOvercategoryProjection_of_isFinal hz

private theorem categoricalEquivalences_homotopyToFinalChart
    {X : SSet.{v}} [X.Quasicategory] (w : X _⦋0⦌) (hw : IsFinal X w)
    (K : SSet.Homotopy (𝟙 X) (SSet.const w)) :
    ∃ m : X ⟶ fixedTargetArrowFiber (SSet.const w), categoricalEquivalences m ∧
      m ≫ pullback.fst _ _ = horizontalArrowDiagram K.h := by
  let s := SSet.const (X := (Δ[0] : SSet.{v})) w
  let a := horizontalArrowDiagram K.h
  have ha : a ≫ arrowEndpoint X 1 = stdSimplex.isTerminalObj₀.from X ≫ s := by
    rw [horizontalArrowDiagram_endpoint_one, K.h₁, SSet.comp_const]
  let m := pullback.lift a (stdSimplex.isTerminalObj₀.from X) ha
  have hm : m ≫ pullback.fst (arrowEndpoint X 1) s = a := pullback.lift_fst _ _ _
  have hms : m ≫ fixedTargetSource s = 𝟙 X := by
    change m ≫ pullback.fst _ _ ≫ arrowEndpoint X 0 = _
    rw [← Category.assoc, hm, horizontalArrowDiagram_endpoint_zero, K.h₀]
  exact ⟨m, categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalences_fixedTargetSource_of_isFinal w hw)
    (hms.symm ▸ categoricalEquivalences.id_mem X), hm⟩

private def fixedTargetArrowFiberPostcomp {X Y : SSet.{v}} (q : X ⟶ Y) (z : X _⦋0⦌) :
    fixedTargetArrowFiber (SSet.const z) ⟶
      fixedTargetArrowFiber (SSet.const (q.app (op ⦋0⦌) z)) :=
  pullback.lift (pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{v})).map q) (pullback.snd _ _)
    (by
      rw [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp, ← Category.assoc, pullback.condition,
        Category.assoc, SSet.const_comp])

set_option backward.isDefEq.respectTransparency false in
private theorem trivialKanFibrations_fixedTargetArrowFiberPostcomp {X Y : SSet.{v}}
    (q : X ⟶ Y) (hq : rightFibrations q) (z : X _⦋0⦌) :
    trivialKanFibrations (fixedTargetArrowFiberPostcomp q z) := by
  let j := stdSimplex.δ.{v} (0 : Fin 2)
  let Q := Functor.PullbackObjObj.ofHasPullback internalHom j q
  let E := pointCotensorNatIso.{v}
  let Qf : Q.pt ⟶ (ihom (Δ[0] : SSet.{v})).obj X := Q.fst
  let Qs : Q.pt ⟶ (ihom (Δ[1] : SSet.{v})).obj Y := Q.snd
  let Qp : (ihom (Δ[1] : SSet.{v})).obj X ⟶ Q.pt := Q.π
  let qt : Q.pt ⟶ X := Qf ≫ E.hom.app X
  let x := SSet.const (X := (Δ[0] : SSet.{v})) z
  let y := SSet.const (X := (Δ[0] : SSet.{v})) (q.app (op ⦋0⦌) z)
  let hw : x ≫ q = y := SSet.const_comp z q
  let f := arrowEndpoint X 1
  let g := arrowEndpoint Y 1
  let b := (ihom (Δ[1] : SSet.{v})).map q
  let m := fixedTargetArrowFiberPostcomp q z
  have hb : IsPullback qt Qs q g :=
    Q.isPullback.of_iso (Iso.refl _) (E.app X) (Iso.refl _) (E.app Y)
      (by rw [Iso.refl_hom, Category.id_comp]; rfl)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id])
      (E.hom.naturality q)
      ((pre_terminal_pointCotensor Y).trans (Category.id_comp g).symm)
  have hπt : Qp ≫ qt = f := by
    change Qp ≫ Qf ≫ E.hom.app X = f
    rw [← Category.assoc, show Qp ≫ Qf = (pre j).app X from Q.π_fst]
    exact pre_terminal_pointCotensor X
  have hπs : Qp ≫ Qs = b := Q.π_snd
  let s := pullback.snd f x
  let t := pullback.snd g y
  let v := pullback.fst f x
  let w := pullback.fst g y
  have hh : (t ≫ x) ≫ q = w ≫ g := by rw [Category.assoc, hw]; exact pullback.condition.symm
  let c := pullback.lift (t ≫ x) w hh ≫ hb.isoPullback.inv
  have hct : c ≫ qt = t ≫ x := by
    dsimp only [c]
    rw [Category.assoc, hb.isoPullback_inv_fst, pullback.lift_fst]
  have hcs : c ≫ Qs = w := by
    dsimp only [c]
    rw [Category.assoc, hb.isoPullback_inv_snd, pullback.lift_snd]
  have hr : IsPullback c t qt x := by
    apply IsPullback.of_right _ hct hb.flip
    rw [hcs, hw]
    exact IsPullback.of_hasPullback g y
  have hmt : m ≫ t = s := pullback.lift_snd _ _ _
  have hms : m ≫ w = v ≫ b := pullback.lift_fst _ _ _
  have hmc : v ≫ Qp = m ≫ c := by
    apply hb.hom_ext
    · rw [Category.assoc, hπt, Category.assoc, hct, ← Category.assoc, hmt, pullback.condition]
    · rw [Category.assoc, hπs, Category.assoc, hcs, hms]
  have h : IsPullback v m Qp c := by
    apply IsPullback.of_bot _ hmc hr
    rw [hmt, hπt]
    exact IsPullback.of_hasPullback f x
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  exact (monomorphisms SSet.{v}).rlp.of_isPullback h
    (rlp_monomorphisms_internalHomComparison_of_rightAnodyne
      rightAnodyneExtensions_terminalEndpoint hq Q)

/-- Restrict the coherent target chart to a literal comma fiber.
The section homotopy contracts that fiber to the actual target counit.
Postcomposition along the source right fibration then gives an equivalence
to the strict target slice in the fixed-target category. -/
theorem exists_arrowPointCommaTargetChartFiber
    {Y : SSet.{v + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌)
    (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (hFin : IsFiberFinal (arrowPointCommaBase F) (σ.app (op ⦋0⦌) U))
    (H : SSet.Homotopy (𝟙 (arrowPointComma F)) (arrowPointCommaBase F ≫ σ))
    (hH : H.h ≫ arrowPointCommaBase F =
      fst (arrowPointComma F) (Δ[1] : SSet.{v + 1}) ≫ arrowPointCommaBase F) :
    let p := arrowPointCommaBase F
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) U
    let Z := sliceOver F
    let j := horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F)
    let t := SSet.const (X := (Δ[0] : SSet.{v + 1})) (r.app (op ⦋0⦌) U)
    ∃ J : pullback p b ⟶ fixedTargetArrowFiber t,
      categoricalEquivalences J ∧ J ≫ pullback.fst (arrowEndpoint Z 1) t = pullback.fst p b ≫ j := by
  intro p b Z j t
  let D := pullback p b
  let l := pullback.fst p b
  let y := σ.app (op ⦋0⦌) U
  have hy : p.app (op ⦋0⦌) y = U :=
    ConcreteCategory.congr_hom (congr_app hb (op ⦋0⦌)) U
  let w := strictFiberVertex p y hy
  have hw : IsFinal D w := (isFiberFinal_iff p hy).1 hFin
  let q := l ≫ arrowPointCommaSlice F
  have hwq : q.app (op ⦋0⦌) w = r.app (op ⦋0⦌) U := by
    change (arrowPointCommaSlice F).app (op ⦋0⦌) (l.app (op ⦋0⦌) w) = _
    rw [strictFiberVertex_fst]
    exact ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) U
  obtain ⟨i, _, hi⟩ := exists_arrowPointCommaProbeFiberIso F U
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  have hq : rightFibrations q := by
    change rightFibrations (pullback.fst p b ≫ arrowPointCommaSlice F)
    rw [← hi]
    exact rightFibrations.comp_mem _ _ (rightFibrations.of_isIso _)
      (rightFibrations.pullback_snd _
        _ ((isRightFibration_iff_rightFibrations _).1
          (IntervalCorrespondence.isRightFibration_fixedTargetSource b)))
  let : InnerFibration q := ((isRightFibration_iff_rightFibrations _).2 hq).innerFibration
  let : D.Quasicategory := quasicategory_of_innerFibration q
  obtain ⟨K, hKl⟩ := homotopyStrictFiberConstant p σ hb H hH U
  obtain ⟨m, hm, hm₁⟩ := categoricalEquivalences_homotopyToFinalChart w hw K
  let q' := fixedTargetArrowFiberPostcomp q w
  have hq' : categoricalEquivalences q' := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_fixedTargetArrowFiberPostcomp q hq w
  let v' := SSet.const (X := (Δ[0] : SSet.{v + 1})) (q.app (op ⦋0⦌) w)
  let i' := pullback.congrHom (f₁ := arrowEndpoint Z 1) rfl (congrArg (SSet.const (X := Δ[0])) hwq)
  let J := m ≫ q' ≫ i'.hom
  have hi' : i'.hom ≫ pullback.fst (arrowEndpoint Z 1) t = pullback.fst (arrowEndpoint Z 1) v' := by
    rw [pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
  refine ⟨J, categoricalEquivalences.comp_mem _ _ hm
    (categoricalEquivalences.comp_mem _ _ hq' (categoricalEquivalences.of_isIso _)), ?_⟩
  dsimp only [J]
  simp only [Category.assoc, hi']
  have hq₁ : q' ≫ pullback.fst (arrowEndpoint Z 1) v' =
      pullback.fst (arrowEndpoint D 1) (SSet.const w) ≫ (ihom (Δ[1] : SSet.{v + 1})).map q :=
    pullback.lift_fst _ _ _
  rw [hq₁, ← Category.assoc m, hm₁, ← horizontalArrowDiagram_postcomp]
  change horizontalArrowDiagram (K.h ≫ l ≫ arrowPointCommaSlice F) = _
  rw [← Category.assoc, hKl, Category.assoc, horizontalArrowDiagram_comp]

set_option backward.isDefEq.respectTransparency false in
/-- The coherent target chart is a Cartesian equivalence after every actual
base change. The two projections identify its literal arrow and base. -/
theorem exists_arrowPointCommaTargetChartEquivalence
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (hr : IsQuasicategoryLeftAdjoint (sliceProj F) r) :
    let p := arrowPointCommaBase F
    let d := arrowEndpoint (sliceOver F) 1
    let q := pullback.snd d r
    ∃ (ε : SSet.Homotopy (r ≫ sliceProj F) (𝟙 Y)) (σ : Y ⟶ arrowPointComma F)
      (H : SSet.Homotopy (𝟙 (arrowPointComma F)) (p ≫ σ))
      (j : arrowPointComma F ⟶ pullback d r) (hj : j ≫ q = p),
      σ ≫ arrowPointCommaEval F = horizontalArrowDiagram ε.h ∧
      H.h ≫ p = fst (arrowPointComma F) (Δ[1] : SSet.{v + 1}) ≫ p ∧
      j ≫ pullback.fst d r = horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F) ∧
      j ≫ pullback.fst d r ≫ arrowEndpoint (sliceOver F) 0 = arrowPointCommaSlice F ∧
      (∀ e : (Δ[1] : SSet.{v + 1}) ⟶ arrowPointComma F,
        HigherToposTheory.IsCartesianEdge p e → HigherToposTheory.IsCartesianEdge q (e ≫ j)) ∧
      ∀ {B : SSet.{v + 1}} (g : B ⟶ Y),
        categoricalEquivalences (baseChangeMap hj g) := by
  intro p d q
  let E := arrowPointComma F
  let Z := sliceOver F
  obtain ⟨ε, σ, hε, hσε, hb, H, hH, hs, ht, hc⟩ :=
    exists_arrowPointCommaTargetChart hY F r hr
  let m := horizontalArrowDiagram (H.h ≫ arrowPointCommaSlice F)
  have hσF : σ ≫ arrowPointCommaSlice F = r := by
    have h' : m ≫ arrowEndpoint Z 1 = p ≫ σ ≫ arrowPointCommaSlice F := by
      rw [horizontalArrowDiagram_endpoint_one, ← Category.assoc, H.h₁, Category.assoc]
    have h : p ≫ σ ≫ arrowPointCommaSlice F = p ≫ r := h'.symm.trans ht
    calc
      σ ≫ arrowPointCommaSlice F = (σ ≫ p) ≫ σ ≫ arrowPointCommaSlice F := by
        rw [hb, Category.id_comp]
      _ = (σ ≫ p) ≫ r :=
        (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) h).trans (Category.assoc _ _ _).symm)
      _ = r := by rw [hb, Category.id_comp]
  let j : E ⟶ pullback d r := pullback.lift m p ht
  have hj : j ≫ q = p := pullback.lift_snd _ _ _
  have hj₁ : j ≫ pullback.fst d r = m := pullback.lift_fst _ _ _
  have hj₀ : j ≫ pullback.fst d r ≫ arrowEndpoint Z 0 = arrowPointCommaSlice F := by
    rw [← Category.assoc, hj₁, hs]
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  have hZ := EtaleSliceFibration.isCartesianFibration_targetEval (isInfinityTopos_simplicialOvercategory hY F)
  have hY' := EtaleSliceFibration.isCartesianFibration_targetEval hY
  have hEval := isRightFibration_arrowPointCommaEval F
  have hp : IsCartesianFibration p := isCartesianFibration_comp hEval.isCartesianFibration hY'
  have hq : IsCartesianFibration q := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback d r) hZ
  have hCart (e : (Δ[1] : SSet.{v + 1}) ⟶ E) (he : HigherToposTheory.IsCartesianEdge p e) :
      HigherToposTheory.IsCartesianEdge q (e ≫ j) := by
    apply (hZ.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback d r) (e ≫ j)).2
    rw [Category.assoc, hj₁]
    exact hc e ((HigherToposTheory.isCartesianEdge_comp_of_isRightFibration_iff hEval hY' e).1 he)
  refine ⟨ε, σ, H, j, hj, hσε, hH, hj₁, hj₀, hCart, fun {_} g ↦ ?_⟩
  have hTest (U : Y _⦋0⦌) : categoricalEquivalences (baseChangeMap hj (SSet.const (X := Δ[0]) U)) := by
    let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) U
    let t := SSet.const (X := (Δ[0] : SSet.{v + 1})) (r.app (op ⦋0⦌) U)
    obtain ⟨J, hJ, hJ₁⟩ := exists_arrowPointCommaTargetChartFiber F U r σ hσF hb
      (isFiberFinal_targetCounitVertex F U r ε (hε U) σ hσε hσF hb) H hH
    have hpb := (IsPullback.of_hasPullback q b).paste_horiz (IsPullback.of_hasPullback d r)
    have hpb' : IsPullback (pullback.fst q b ≫ pullback.fst d r) (pullback.snd q b) d t := by
      have hbr : b ≫ r = t := SSet.const_comp U r
      exact hbr ▸ hpb
    let T := hpb'.isoPullback
    have ht' : baseChangeMap hj b ≫ T.hom = J := by
      apply pullback.hom_ext
      · rw [Category.assoc, hpb'.isoPullback_hom_fst, hJ₁, ← Category.assoc,
          baseChangeMap_fst, Category.assoc, hj₁]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    exact categoricalEquivalences.of_postcomp _ T.hom (categoricalEquivalences.of_isIso _)
      (ht'.symm ▸ hJ)
  have inst (p' : E ⟶ Y) (h : j ≫ q = p')
      (hp' : IsCartesianFibration p')
      (hc' : ∀ e : (Δ[1] : SSet.{v + 1}) ⟶ E, HigherToposTheory.IsCartesianEdge p' e → HigherToposTheory.IsCartesianEdge q (e ≫ j))
      (hT : ∀ U : Y _⦋0⦌, categoricalEquivalences (baseChangeMap h (SSet.const (X := Δ[0]) U))) :
      categoricalEquivalences (baseChangeMap h g) := by
    subst p'
    apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
    exact categoricalEquivalence_baseChangeMap_of_cartesianFibration_vertexFibers j q g hp' hq hc'
      fun U ↦ (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 (hT U)
  exact inst p hj hp hCart hTest

/-- Include the original compact class while keeping the display and its
map to the fixed target. -/
def compactArrowPointCommaInclusion {Y : SSet.{v + 1}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointComma Y F ⟶ arrowPointComma F :=
  pullback.lift (compactArrowPointCommaEval Y F) (compactArrowPointCommaSlice Y F)
    (indexedArrowPointCommaEval_arrowEndpoint_zero _ _)

@[reassoc]
theorem compactArrowPointCommaInclusion_eval {Y : SSet.{v + 1}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointCommaInclusion F ≫ arrowPointCommaEval F = compactArrowPointCommaEval Y F :=
  pullback.lift_fst _ _ _

theorem compactArrowPointCommaInclusion_base {Y : SSet.{v + 1}} [Y.Quasicategory] (F : Y _⦋0⦌) :
    compactArrowPointCommaInclusion F ≫ arrowPointCommaBase F = compactArrowPointCommaBase Y F := by
  exact compactArrowPointCommaInclusion_eval_assoc F (arrowEndpoint Y 1)

set_option backward.isDefEq.respectTransparency false in
/-- Over a fixed probe the inclusion of compact displays is fully faithful. -/
theorem isFullyFaithful_compactArrowPointCommaInclusion_fiber
    {Y : SSet.{v + 1}} [Y.Quasicategory] (F U : Y _⦋0⦌) :
    SimplicialMap.IsFullyFaithful (baseChangeMap (compactArrowPointCommaInclusion_base F)
      (SSet.const (X := (Δ[0] : SSet.{v + 1})) U)) := by
  let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) U
  let L := etaleLocallyConstantCompactArrows Y
  let A := arrowClassFullSubcategory L
  let a := arrowEndpoint Y 0
  let c := compactArrowPointCommaArrow Y F
  let i := compactArrowPointCommaInclusion F
  let e := arrowPointCommaEval F
  let E := pullback (arrowPointCommaBase F) b
  let B := pullback.fst (arrowPointCommaBase F) b ≫ e
  let m := baseChangeMap (compactArrowPointCommaInclusion_base F) b
  have hs : i ≫ arrowPointCommaSlice F = compactArrowPointCommaSlice Y F := pullback.lift_snd _ _ _
  have hP : IsPullback c i A.ι e := IsPullback.of_bot
    (by rw [hs]; exact IsPullback.of_hasPullback (A.ι ≫ a) (sliceProj F))
    (compactArrowPointCommaInclusion_eval F).symm (IsPullback.of_hasPullback a (sliceProj F))
  have hb := (isPullback_baseChangeMap (compactArrowPointCommaInclusion_base F) b).flip.paste_vert
    hP.flip
  let C := A.preimage B
  let k := A.preimageIsoPullback B
  let j := hb.isoPullback ≪≫ k.symm
  have h : j.hom ≫ C.ι = m := by
    change (hb.isoPullback.hom ≫ k.inv) ≫ C.ι = m
    rw [Category.assoc, ← Subcomplex.preimageIsoPullback_hom_fst, Iso.inv_hom_id_assoc,
      IsPullback.isoPullback_hom_fst]
  have hC : C = fullSubcategory E (fun x ↦ arrowVertexEquiv Y
      (HomotopyCategory.objEquiv ((mapHomotopyCategory B).obj x)) ∈ L) := by
    ext n z
    change B.app n z ∈ (fullSubcategory _
      (fun x ↦ arrowVertexEquiv Y (HomotopyCategory.objEquiv x) ∈ L)).obj n ↔ _
    simp only [mem_fullSubcategory_obj, ← NatTrans.naturality_apply B]
    rfl
  let : InnerFibration (arrowPointCommaBase F) := ⟨((isCocartesianFibration_iff_shared _).1
    (isCocartesianFibration_arrowPointCommaBase F)).1⟩
  let : InnerFibration (pullback.snd (arrowPointCommaBase F) b) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      ((innerFibration_iff (arrowPointCommaBase F)).1 inferInstance))
  let : E.Quasicategory := quasicategory_of_innerFibration (pullback.snd (arrowPointCommaBase F) b)
  have hι : SimplicialMap.IsFullyFaithful C.ι := by
    rw [hC]
    exact isFullyFaithful_fullSubcategory_ι _
  have hj : SimplicialMap.IsFullyFaithful j.hom :=
    OrdinaryNerveAdjunction.isFullyFaithful_of_isIso j.hom
  change SimplicialMap.IsFullyFaithful m
  rw [← h]
  exact AccessibleLocalization.isFullyFaithful_comp hj hι

set_option backward.isDefEq.respectTransparency false in
/-- The same coherent chart restricts to compact families and is fully
faithful on every strict probe fiber. -/
theorem exists_compactArrowPointCommaTargetChart
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F)
    (hr : IsQuasicategoryLeftAdjoint (sliceProj F) r) :
    let p := compactArrowPointCommaBase Y F
    let d := arrowEndpoint (sliceOver F) 1
    let q := pullback.snd d r
    ∃ (j : compactArrowPointComma Y F ⟶ pullback d r) (hj : j ≫ q = p),
      j ≫ pullback.fst d r ≫ arrowEndpoint (sliceOver F) 0 = compactArrowPointCommaSlice Y F ∧
      (∀ e : (Δ[1] : SSet.{v + 1}) ⟶ compactArrowPointComma Y F,
        HigherToposTheory.IsCartesianEdge p e → HigherToposTheory.IsCartesianEdge q (e ≫ j)) ∧
      ∀ U : Y _⦋0⦌, SimplicialMap.IsFullyFaithful
        (baseChangeMap hj (SSet.const (X := Δ[0]) U)) := by
  intro p d q
  obtain ⟨_, _, _, j, hj, _, _, _, hsource, hCart, hjFib⟩ :=
    exists_arrowPointCommaTargetChartEquivalence hY F r hr
  let i := compactArrowPointCommaInclusion F
  let k := i ≫ j
  let hi := compactArrowPointCommaInclusion_base F
  have hk : k ≫ q = p := (Category.assoc i j q).trans ((congrArg (i ≫ ·) hj).trans hi)
  refine ⟨k, hk, ?_, ?_, fun U ↦ ?_⟩
  · change (i ≫ j) ≫ pullback.fst d r ≫ arrowEndpoint (sliceOver F) 0 = _
    rw [Category.assoc, hsource]
    exact pullback.lift_snd _ _ _
  · intro e he
    have he' : HigherToposTheory.IsCartesianEdge (arrowPointCommaBase F) (e ≫ i) := by
      apply isCartesianEdge_comp (arrowPointCommaEval F) (arrowEndpoint Y 1)
      · exact ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
          (isRightFibration_arrowPointCommaEval F)).2 _
      · rw [Category.assoc, compactArrowPointCommaInclusion_eval]
        exact (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2
          (isPullbackSquare_compactArrowPointCommaEval_of_isCartesianEdge hY F he)
    simpa only [k, Category.assoc] using hCart (e ≫ i) he'
  · let b := SSet.const (X := (Δ[0] : SSet.{v + 1})) U
    have heq : baseChangeMap hk b = baseChangeMap hi b ≫ baseChangeMap hj b := by
      apply pullback.hom_ext
      · rw [baseChangeMap_fst hk, Category.assoc, baseChangeMap_fst hj,
          ← Category.assoc (baseChangeMap hi b), baseChangeMap_fst hi]
        rfl
      · rw [baseChangeMap_snd hk, Category.assoc, baseChangeMap_snd hj, baseChangeMap_snd hi]
    have hJ : SimplicialMap.IsFullyFaithful (baseChangeMap hj b) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 (hjFib b))).1
    rw [heq]
    exact AccessibleLocalization.isFullyFaithful_comp (isFullyFaithful_compactArrowPointCommaInclusion_fiber F U) hJ

set_option backward.isDefEq.respectTransparency false in
/-- Forget the fixed-target slice in the actual endpoint chart square.
Its target edge is the literal image of the probe under the target
inverse image and slice projection, and the square is Cartesian. -/
theorem compactEndpointChart_probeArrow
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) {B : SSet.{v + 1}} (p : B ⟶ Y)
    (j : B ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hj : j ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = p)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ B)
    (he : HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ j)) :
    let α := e ≫ p ≫ r ≫ sliceProj F
    let V := e ≫ j ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    V ≫ arrowEndpoint Y 1 = α ∧ HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1) V := by
  intro α V
  let Z := sliceOver F
  let L := sliceProj F
  let d := arrowEndpoint Z 1
  let Q := pullback.fst d r
  let q := pullback.snd d r
  let : Z.Quasicategory := quasicategory_simplicialOvercategory _
  have hZ := EtaleSliceFibration.isCartesianFibration_targetEval (isInfinityTopos_simplicialOvercategory hY F)
  have hV₀ : V ≫ arrowEndpoint Y 1 = α := by
    change (e ≫ j ≫ Q ≫ (ihom (Δ[1] : SSet.{v + 1})).map L) ≫ arrowEndpoint Y 1 = _
    simp only [Category.assoc, LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
    rw [← Category.assoc Q, show Q ≫ d = q ≫ r from pullback.condition, Category.assoc,
      ← Category.assoc j q (r ≫ L), hj]
  have hC := (hZ.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback d r) (e ≫ j)).1 he
  have hL : IsRightFibration L := isRightFibration_simplicialOvercategoryProjection _
  have hCV : HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1) V := by
    have h := (SliceClassification.isPullbackSquare_iff_comp_rightFibration hL
      (uncurry ((e ≫ j) ≫ Q))).1 ((isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hC)
    apply (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).2
    rw [show V = ((e ≫ j) ≫ Q) ≫ (ihom (Δ[1] : SSet.{v + 1})).map L by
      simp only [V, Q, d, L, Z, Category.assoc], uncurry_natural_right]
    exact h
  exact ⟨hV₀, hCV⟩

set_option backward.isDefEq.respectTransparency false in
/-- After forgetting to the underlying product targets, the chart of the
actual source endpoint is the native slice pullback of the chart of the
actual terminal endpoint. The probe map is the image under the target
inverse image and slice projection. -/
theorem compactEndpointChart_probePullback
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) {B : SSet.{v + 1}} (p : B ⟶ Y)
    (j : B ⟶ pullback (arrowEndpoint (sliceOver F) 1) r)
    (hj : j ≫ pullback.snd (arrowEndpoint (sliceOver F) 1) r = p)
    (e : (Δ[1] : SSet.{v + 1}) ⟶ B)
    (he : HigherToposTheory.IsCartesianEdge (pullback.snd (arrowEndpoint (sliceOver F) 1) r) (e ≫ j)) :
    let u₁ := e ≫ p ≫ r ≫ sliceProj F
    let f := Edge.mk' (SSet.yonedaEquiv u₁)
    let V := e ≫ j ≫ pullback.fst (arrowEndpoint (sliceOver F) 1) r ≫
      (ihom (Δ[1] : SSet.{v + 1})).map (sliceProj F)
    ∃ hV : V ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm f.edge,
      ∀ {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)},
        (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g →
        Nonempty (SSet.HomotopyCategory.mk
            (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V))
              (arrowSquare_target_faces f hV).1) ≅
          SSet.HomotopyCategory.mk ((typedSlicePullback f g).app (op ⦋0⦌)
            (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V))
              (arrowSquare_target_faces f hV).2))) := by
  intro u₁ f V
  obtain ⟨hα, hCart⟩ := compactEndpointChart_probeArrow hY F r p j hj e he
  have hV₀ : V ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm f.edge :=
    hα.trans (Equiv.symm_apply_apply _ _).symm
  exact ⟨hV₀, fun hg ↦ probeEndpointSlice_pullback
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) f V hCart hV₀ hg⟩

/-- Transpose the actual target counit square. The arrow between its
two product targets is the slice pullback of the probe along the
terminal target projection. -/
theorem targetCounitChart_probeBasePullback
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (u₁ : (Δ[1] : SSet.{v + 1}) ⟶ Y)
    (hu₁ : HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1) (u₁ ≫ σ ≫ arrowPointCommaEval F)) :
    let R := u₁ ≫ σ ≫ arrowPointCommaEval F
    let V := arrowTranspose R
    let f := arrowVertexEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ R))
    ∃ hV : V ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm f.edge,
      arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)) = u₁ ∧
      arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)) =
        u₁ ≫ r ≫ sliceProj F ∧
      ∀ {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)},
        (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight g →
        Nonempty (SSet.HomotopyCategory.mk
            (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V))
              (arrowSquare_target_faces f hV).1) ≅
          SSet.HomotopyCategory.mk ((typedSlicePullback f g).app (op ⦋0⦌)
            (arrowVertexInSliceOfEq (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V))
              (arrowSquare_target_faces f hV).2))) := by
  intro R V f
  have ht : V ≫ arrowEndpoint Y 1 = SSet.yonedaEquiv.symm f.edge := by
    change arrowTranspose R ≫ arrowEndpoint Y 1 =
      SSet.yonedaEquiv.symm (arrowVertexEdge (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ R))).edge
    rw [arrowTranspose_comp_arrowEndpoint_one, arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
  refine ⟨ht, ?_, ?_, fun hg ↦ probeEndpointSlice_pullback
    (EtaleSliceFibration.isCartesianFibration_targetEval hY) f V
    ((isCartesianEdge_arrowTranspose_iff R).2 hu₁) ht hg⟩
  · change arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ arrowTranspose R)) = u₁
    rw [arrowVertexEquiv_δ_zero_arrowTranspose]
    change (u₁ ≫ σ ≫ arrowPointCommaEval F) ≫ arrowEndpoint Y 1 = _
    simp only [Category.assoc]
    change u₁ ≫ σ ≫ arrowPointCommaBase F = _
    rw [hb, Category.comp_id]
  · change arrowVertexEquiv Y (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ arrowTranspose R)) = _
    rw [arrowVertexEquiv_δ_one_arrowTranspose]
    change (u₁ ≫ σ ≫ arrowPointCommaEval F) ≫ arrowEndpoint Y 0 = _
    simp only [Category.assoc]
    have hproj : arrowPointCommaEval F ≫ arrowEndpoint Y 0 =
        arrowPointCommaSlice F ≫ sliceProj F := pullback.condition
    rw [hproj, ← Category.assoc σ, hs]

open SSet.HomotopyCategory (homMk)

private theorem probeTriangle_firstFace_source {X : SSet.{v}} (q : (Δ[2] : SSet.{v}) ⟶ X)
    {x z : X _⦋0⦌} (d : Edge x z)
    (hd : stdSimplex.δ (1 : Fin 3) ≫ q = SSet.yonedaEquiv.symm d.edge) :
    X.δ (1 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ q)) = x := by
  have h : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, hd,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, d.src_eq]

private theorem probeTriangle_firstFace_target {X : SSet.{v}} (q : (Δ[2] : SSet.{v}) ⟶ X)
    {y z : X _⦋0⦌} (e : Edge y z)
    (he : stdSimplex.δ (0 : Fin 3) ≫ q = SSet.yonedaEquiv.symm e.edge) :
    X.δ (0 : Fin 2) (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ q)) = y := by
  have h : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
      stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    fin_cases i
    rfl
  rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h, Category.assoc, he,
    stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, e.src_eq]

/-- The actual diagonal of a pullback square gives a product in the slice
over its terminal corner. The two product projections lie over the two
original sides of the square. -/
theorem pullbackSquareProductInTargetSlice
    {X : SSet.{v}} [X.Quasicategory] {x a b t : X _⦋0⦌}
    {l : Edge x a} {u : Edge x b} {f : Edge a t} {g : Edge b t}
    (P : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X)
    (hp : IsPullbackSquare P) (hP : IsSquareWithSides P l u f g)
    (d : Edge x t)
    (hd : SSet.yonedaEquiv.symm d.edge = lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 _) ≫ P) :
    ∃ (l' : Edge (overcategoryVertex d) (overcategoryVertex f))
      (u' : Edge (overcategoryVertex d) (overcategoryVertex g)),
      (l'.map (sliceProj t)).edge = l.edge ∧
      (u'.map (sliceProj t)).edge = u.edge ∧
      Nonempty (IsLimit (BinaryFan.mk (homMk l') (homMk u'))) := by
  let L := sliceProj t
  have hL : IsRightFibration L := isRightFibration_simplicialOvercategoryProjection _
  let : (sliceOver t).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨D, hD⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId d)
  obtain ⟨F, hF⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId f)
  obtain ⟨G, hG⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId g)
  change L.app (op ⦋1⦌) D.edge = d.edge at hD
  change L.app (op ⦋1⦌) F.edge = f.edge at hF
  change L.app (op ⦋1⦌) G.edge = g.edge at hG
  let em {Z : SSet.{v}} {i j : Z _⦋0⦌} (e : Edge i j) : (Δ[1] : SSet.{v}) ⟶ Z :=
    SSet.yonedaEquiv.symm e.edge
  have hd₀ : em D ≫ L = stdSimplex.δ (1 : Fin 3) ≫ (squareTriangle 0 ≫ P) := by
    change SSet.yonedaEquiv.symm D.edge ≫ L = _
    rw [SSet.yonedaEquiv_symm_comp, hD, hd, ← Category.assoc, triangle_diagonal]
  have hd₁ : em D ≫ L = stdSimplex.δ (1 : Fin 3) ≫ (squareTriangle 1 ≫ P) := by
    change SSet.yonedaEquiv.symm D.edge ≫ L = _
    rw [SSet.yonedaEquiv_symm_comp, hD, hd, ← Category.assoc, triangle_diagonal]
  have hf : em F ≫ L = stdSimplex.δ (0 : Fin 3) ≫ (squareTriangle 1 ≫ P) := by
    change SSet.yonedaEquiv.symm F.edge ≫ L = _
    rw [SSet.yonedaEquiv_symm_comp, hF, hP.bottom, ← Category.assoc, squareTriangle_one_last]
    rfl
  have hg : em G ≫ L = stdSimplex.δ (0 : Fin 3) ≫ (squareTriangle 0 ≫ P) := by
    change SSet.yonedaEquiv.symm G.edge ≫ L = _
    rw [SSet.yonedaEquiv_symm_comp, hG, hP.right, ← Category.assoc, squareTriangle_zero_last]
    rfl
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge L).1 hL).2
  obtain ⟨S, hS₀, hS₁, hSL⟩ := (hCart (em G)).exists_triangle (em D)
    (D.δ_zero_yonedaEquiv_symm.trans G.δ_zero_yonedaEquiv_symm.symm) (squareTriangle 0 ≫ P) hg.symm hd₀.symm
  obtain ⟨T, hT₀, hT₁, hTL⟩ := (hCart (em F)).exists_triangle (em D)
    (D.δ_zero_yonedaEquiv_symm.trans F.δ_zero_yonedaEquiv_symm.symm) (squareTriangle 1 ≫ P) hf.symm hd₁.symm
  let Q := isPushout_squareTriangles.desc S T (hS₁.trans hT₁.symm)
  have hQ₀ : squareTriangle 0 ≫ Q = S := isPushout_squareTriangles.inl_desc _ _ _
  have hQ₁ : squareTriangle 1 ≫ Q = T := isPushout_squareTriangles.inr_desc _ _ _
  have hQ : Q ≫ L = P := by
    apply isPushout_squareTriangles.hom_ext
    · rw [← Category.assoc, hQ₀, hSL]
    · rw [← Category.assoc, hQ₁, hTL]
  have hQpb := (SliceClassification.isPullbackSquare_iff_comp_rightFibration hL Q).2 (hQ.symm ▸ hp)
  let L' := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ T))
    (probeTriangle_firstFace_source T D hT₁) (probeTriangle_firstFace_target T F hT₀)
  let U' := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ S))
    (probeTriangle_firstFace_source S D hS₁) (probeTriangle_firstFace_target S G hS₀)
  have hSQ : IsSquareWithSides Q L' U' F G := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change em L' = SSet.ι₀ ≫ Q
      rw [← squareTriangle_one_first, Category.assoc, hQ₁]
      exact Equiv.symm_apply_apply _ _
    · change em U' = leftCylinderEndpoint 0 Δ[1] ≫ Q
      rw [← squareTriangle_zero_first, Category.assoc, hQ₀]
      exact Equiv.symm_apply_apply _ _
    · change em F = leftCylinderEndpoint 1 Δ[1] ≫ Q
      rw [← squareTriangle_one_last, Category.assoc, hQ₁, hT₀]
    · change em G = SSet.ι₁ ≫ Q
      rw [← squareTriangle_zero_last, Category.assoc, hQ₀, hS₀]
  refine ⟨L', U', ?_, ?_, hQpb.nonempty_isLimit_binaryFan hSQ (isFinal_overcategoryVertex_id t)⟩
  · apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (L.app (op ⦋1⦌) L'.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, hSQ.left, Category.assoc, hQ, hP.left]
  · apply SSet.yonedaEquiv.symm.injective
    change SSet.yonedaEquiv.symm (L.app (op ⦋1⦌) U'.edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, hSQ.top, Category.assoc, hQ, hP.top]


open scoped CategoryTheory.Prod

private theorem probeOvercategoryVertexRestrict {X : SSet.{v}}
    (α : (Δ[1] : SSet.{v}) ⟶ X) (m : (Δ[0] : SSet.{v}) ⟶ Δ[1])
    (r : (Δ[0] : SSet.{v}) ⟶ X) (hr : m ≫ α = r)
    (u : (simplicialOvercategory α) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv r
        ((simplicialOvercategoryRestrict (p := α) (r := r) m hr).app (op ⦋0⦌) u)).val =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ m) ≫
          (simplicialOvercategoryVertexEquiv α u).val := by
  have hu : SSet.yonedaEquiv.symm
      ((simplicialOvercategoryRestrict (p := α) (r := r) m hr).app (op ⦋0⦌) u) =
      SSet.yonedaEquiv.symm u ≫ simplicialOvercategoryRestrict (p := α) (r := r) m hr := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [simplicialOvercategoryVertexEquiv_apply, hu, simplicialOvercategoryHomEquiv_restrict,
    ← simplicialOvercategoryVertexEquiv_apply]

private theorem probeOverEdgeVertexOfTriangle
    {X : SSet.{v}} (α : (Δ[1] : SSet.{v}) ⟶ X)
    {x : X _⦋0⦌} (l : Edge x (edgeVertex α 0)) (d : Edge x (edgeVertex α 1))
    (σ : (Δ[2] : SSet.{v}) ⟶ X)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = α)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm d.edge)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm l.edge) :
    ∃ τ : (simplicialOvercategory α) _⦋0⦌,
      (overEdgeToSource α).app (op ⦋0⦌) τ = overcategoryVertex l ∧
      (overEdgeToTarget α).app (op ⦋0⦌) τ = overcategoryVertex d := by
  let j := simplicialJoinStdIso.{v} 0 1
  let c := j.hom ≫ σ
  have hc : simplicialJoinInr (Δ[0] : SSet.{v}) Δ[1] ≫ c = α := by
    rw [← Category.assoc, simplicialJoinStdIso_inr]
    have hInr : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ = SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext k
      fin_cases k <;> rfl
    rw [hInr]
    exact h₀
  let τ := (simplicialOvercategoryVertexEquiv α).symm ⟨c, hc⟩
  have hτ : (simplicialOvercategoryVertexEquiv α τ).val = c := by
    rw [Equiv.apply_symm_apply]
  have hNat (i : Fin 2) :
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ stdSimplex.δ i) ≫ j.hom =
        (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ i.succ := by
    have h := simplicialJoinStdIso_naturality.{v} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    rw [CategoryTheory.Functor.map_id] at h
    refine h.trans ?_
    congr 2
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext k
    fin_cases i <;> fin_cases k <;> rfl
  refine ⟨τ, ?_, ?_⟩
  · apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [overEdgeToSource, probeOvercategoryVertexRestrict, hτ,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change _ ≫ j.hom ≫ σ = _
    have hi : (1 : Fin 2).succ = (2 : Fin 3) := rfl
    rw [← Category.assoc, hNat (1 : Fin 2), hi, Category.assoc, h₂]
  · apply (simplicialOvercategoryVertexEquiv _).injective
    apply Subtype.ext
    rw [overEdgeToTarget, probeOvercategoryVertexRestrict, hτ,
      simplicialOvercategoryVertexEquiv_overcategoryVertex]
    change _ ≫ j.hom ≫ σ = _
    have hi : (0 : Fin 2).succ = (1 : Fin 3) := rfl
    rw [← Category.assoc, hNat (0 : Fin 2), hi, Category.assoc, h₁]

private theorem exists_probePostcomposeLeftAdjoint
    {X : SSet.{v + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{v, v + 1} X) (α : (Δ[1] : SSet.{v + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g)
    (τ : (simplicialOvercategory α) _⦋0⦌) :
    ∃ s : simplicialOvercategory (edgeEndpointPoint α 0) ⟶ simplicialOvercategory α,
      s ≫ overEdgeToSource α = 𝟙 _ ∧
      s.app (op ⦋0⦌) ((overEdgeToSource α).app (op ⦋0⦌) τ) = τ ∧
      IsQuasicategoryLeftAdjoint (s ≫ overEdgeToTarget α) g := by
  let a := overEdgeToSource α
  let i : (Δ[0] : SSet.{v + 1}) ⟶ _ := SSet.const (a.app (op ⦋0⦌) τ)
  let c : (Δ[0] : SSet.{v + 1}) ⟶ _ := SSet.const τ
  have hi : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  have sq : CommSq c i a (𝟙 _) := ⟨(SSet.const_comp _ _).trans (Category.comp_id _).symm⟩
  have haLift := trivialKanFibrations_overEdgeToSource α
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at haLift
  obtain ⟨ℓ⟩ := (haLift _ (monomorphisms.infer_property i)).sq_hasLift sq |>.exists_lift
  let s := ℓ.l
  have hs : s ≫ a = 𝟙 _ := ℓ.fac_right
  have hτ : s.app (op ⦋0⦌) (a.app (op ⦋0⦌) τ) = τ := by
    have h : SSet.const (X := (Δ[0] : SSet.{v + 1})) (s.app (op ⦋0⦌) (a.app (op ⦋0⦌) τ)) =
        SSet.const τ := (SSet.const_comp _ _).symm.trans ℓ.fac_left
    simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  refine ⟨s, hs, hτ, ?_⟩
  exact EtaleSliceFibration.isQuasicategoryLeftAdjoint_slicePullbackPostcompose hX α hg s hs

/-- Slice postcomposition can be chosen to take the actual source endpoint
of a pullback square to its literal diagonal. That diagonal is the product
of the two terminal arrows, with the original projection edges. -/
theorem exists_probePostcomposeProduct
    {X : SSet.{v + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{v, v + 1} X)
    (α : (Δ[1] : SSet.{v + 1}) ⟶ X)
    {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hG : (slicePullbackCorrespondence α).IsAssociatedRight G)
    {x a : X _⦋0⦌} {l : Edge x a} {u : Edge x (edgeVertex α 0)} {f : Edge a (edgeVertex α 1)}
    (P : (Δ[1] : SSet.{v + 1}) ⊗ Δ[1] ⟶ X)
    (hp : IsPullbackSquare P) (hP : IsSquareWithSides P l u f (edgeOfMap α))
    (d : Edge x (edgeVertex α 1))
    (hd : SSet.yonedaEquiv.symm d.edge = lift (𝟙 (Δ[1] : SSet.{v + 1})) (𝟙 _) ≫ P) :
    ∃ F : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
        simplicialOvercategory (edgeEndpointPoint α 1),
      IsQuasicategoryLeftAdjoint F G ∧
      F.app (op ⦋0⦌) (overcategoryVertex u) = overcategoryVertex d ∧
      ∃ (l' : Edge (overcategoryVertex d) (overcategoryVertex f))
        (u' : Edge (overcategoryVertex d) (overcategoryVertex (edgeOfMap α))),
        (l'.map (sliceProj (edgeVertex α 1))).edge = l.edge ∧
        (u'.map (sliceProj (edgeVertex α 1))).edge = u.edge ∧
        Nonempty (IsLimit (BinaryFan.mk (homMk l') (homMk u'))) := by
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ (squareTriangle 0 ≫ P) = α := by
    rw [← Category.assoc, squareTriangle_zero_last]
    change lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ P = α
    rw [← hP.right]
    exact Equiv.symm_apply_apply _ _
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ (squareTriangle 0 ≫ P) = SSet.yonedaEquiv.symm d.edge := by
    rw [← Category.assoc, triangle_diagonal, hd]
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ (squareTriangle 0 ≫ P) = SSet.yonedaEquiv.symm u.edge := by
    rw [← Category.assoc, squareTriangle_zero_first, hP.top]
    rfl
  obtain ⟨τ, ht₀, ht₁⟩ := probeOverEdgeVertexOfTriangle α u d (squareTriangle 0 ≫ P) h₀ h₁ h₂
  obtain ⟨s, _, hs, hadj⟩ := exists_probePostcomposeLeftAdjoint hX α hG τ
  refine ⟨s ≫ overEdgeToTarget α, hadj, ?_, pullbackSquareProductInTargetSlice P hp hP d hd⟩
  change (overEdgeToTarget α).app (op ⦋0⦌) (s.app (op ⦋0⦌) (overcategoryVertex u)) = _
  rw [← ht₀, hs, ht₁]


private theorem exists_edgeOfPullbackSquareDiagonal {X : SSet.{v}} {x a b t : X _⦋0⦌}
    {l : Edge x a} {u : Edge x b} {f : Edge a t} {g : Edge b t}
    {P : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ X} (hs : IsSquareWithSides P l u f g) :
    ∃ d : Edge x t,
      SSet.yonedaEquiv.symm d.edge = lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 _) ≫ P := by
  let d := lift (𝟙 (Δ[1] : SSet.{v})) (𝟙 _) ≫ P
  have hFace (i : Fin 2) : X.δ i (SSet.yonedaEquiv d) =
      P.app (op ⦋0⦌) (squareShapeVertex (1 - i) (1 - i)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp]
    apply congrArg (P.app (op ⦋0⦌))
    change (SSet.yonedaEquiv (stdSimplex.δ i), SSet.yonedaEquiv (stdSimplex.δ i)) = _
    fin_cases i
    · change (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)),
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2))) =
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
      rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
    · change (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)),
          SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2))) =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
      rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  let e := Edge.mk (SSet.yonedaEquiv d)
    ((hFace (1 : Fin 2)).trans hs.corners.1)
    ((hFace (0 : Fin 2)).trans hs.corners.2.2.2)
  exact ⟨e, Equiv.symm_apply_apply _ _⟩

/-- The two literal arrow vertices of a Cartesian square have a native
slice postcomposition chart. Both product projections read back to the
original source face and the original domain edge. -/
theorem exists_arrowProbePostcomposeProduct
    {X : SSet.{v + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{v, v + 1} X)
    {V : (Δ[1] : SSet.{v + 1}) ⟶ (ihom (Δ[1] : SSet.{v + 1})).obj X}
    (hV : HigherToposTheory.IsCartesianEdge (arrowEndpoint X 1) V)
    (α : (Δ[1] : SSet.{v + 1}) ⟶ X) (hα : V ≫ arrowEndpoint X 1 = α)
    {G : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hG : (slicePullbackCorrespondence α).IsAssociatedRight G) :
    let f := edgeOfMap α
    let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
    let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
    let hFaces := arrowSquare_target_faces f (hα.trans (Equiv.symm_apply_apply _ _).symm)
    let x := arrowVertexInSliceOfEq w₀ hFaces.1
    let a := arrowVertexInSliceOfEq w₁ hFaces.2
    ∃ F : simplicialOvercategory (edgeEndpointPoint α 0) ⟶
        simplicialOvercategory (edgeEndpointPoint α 1),
      IsQuasicategoryLeftAdjoint F G ∧
      ∃ (l : Edge (F.app (op ⦋0⦌) x) a)
        (r : Edge (F.app (op ⦋0⦌) x) (overcategoryVertex f)),
        (l.map (sliceProj (edgeVertex α 1))).edge =
          SSet.yonedaEquiv (V ≫ arrowEndpoint X 0) ∧
        (r.map (sliceProj (edgeVertex α 1))).edge = (arrowVertexEdge w₀).edge ∧
        Nonempty (IsLimit (BinaryFan.mk (homMk l) (homMk r))) := by
  intro f w₀ w₁ hFaces x a
  let E : Edge w₀ w₁ := Edge.mk (SSet.yonedaEquiv V)
    (stdSimplex.yonedaEquiv_δ_comp V (1 : Fin 2)).symm
    (stdSimplex.yonedaEquiv_δ_comp V (0 : Fin 2)).symm
  let l := (arrowVertexEdge w₀).ofEq rfl hFaces.1
  let r := (arrowVertexEdge w₁).ofEq rfl hFaces.2
  let P := uncurry V
  have hSq : IsSquareWithSides P l (E.map (arrowEndpoint X 0)) f r := by
    have h := isSquareWithSides_uncurry_edge E
    rw [show SSet.yonedaEquiv.symm E.edge = V from Equiv.symm_apply_apply _ _] at h
    refine h.of_edge_eq rfl rfl ?_ rfl
    change SSet.yonedaEquiv α = (arrowEndpoint X 1).app (op ⦋1⦌) (SSet.yonedaEquiv V)
    rw [← SSet.yonedaEquiv_comp, hα]
  have hPB : IsPullbackSquare P := (isCartesianEdge_arrowTarget_iff_isPullbackSquare V).1 hV
  obtain ⟨d, hd⟩ := exists_edgeOfPullbackSquareDiagonal hSq
  have hSwap : IsPullbackSquare ((β_ (Δ[1] : SSet.{v + 1}) Δ[1]).hom ≫ P) :=
    (isPullbackSquare_swap P).2 hPB
  have hd' : SSet.yonedaEquiv.symm d.edge =
      lift (𝟙 (Δ[1] : SSet.{v + 1})) (𝟙 _) ≫ (β_ _ _).hom ≫ P := by
    rw [hd, ← Category.assoc]
    apply congrArg (· ≫ P)
    apply CartesianMonoidalCategory.hom_ext <;> simp
  obtain ⟨F, hF, hFx, o, p, ho, hp, hProd⟩ :=
    exists_probePostcomposeProduct hX α hG ((β_ _ _).hom ≫ P) hSwap hSq.swap d hd'
  refine ⟨F, hF, o.ofEq hFx.symm rfl, p.ofEq hFx.symm rfl, ?_, hp, ?_⟩
  · change (o.map (sliceProj (edgeVertex α 1))).edge = _
    rw [ho]
    exact (SSet.yonedaEquiv_comp V (arrowEndpoint X 0)).symm
  · have hCast {y} (h : overcategoryVertex d = y) :
        Nonempty (IsLimit (BinaryFan.mk (homMk (o.ofEq h rfl)) (homMk (p.ofEq h rfl)))) := by
      subst y
      exact hProd
    exact hCast hFx.symm


open SSet.HomotopyCategory (mk)

private theorem arrowVertexInSliceOfEq_eq_edgeOfMap
    {Y : SSet.{v}} (w : ((ihom (Δ[1] : SSet.{v})).obj Y) _⦋0⦌)
    (α : (Δ[1] : SSet.{v}) ⟶ Y) (h : arrowVertexEquiv Y w = α)
    {T : Y _⦋0⦌} (hT : (arrowEndpoint Y 1).app (op ⦋0⦌) w = T)
    (hE : edgeVertex α 1 = T) :
    arrowVertexInSliceOfEq w hT = overcategoryVertex ((edgeOfMap α).ofEq rfl hE) := by
  apply (simplicialOvercategoryVertexEquiv _).injective
  apply Subtype.ext
  rw [arrowVertexInSliceOfEq, simplicialOvercategoryVertexEquiv_overcategoryVertex,
    simplicialOvercategoryVertexEquiv_overcategoryVertex]
  change _ ≫ SSet.yonedaEquiv.symm (arrowVertexEdge w).edge =
    _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv α)
  rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h]

private theorem arrowVertexEquiv_target
    {Y : SSet.{v}} (w : ((ihom (Δ[1] : SSet.{v})).obj Y) _⦋0⦌) :
    edgeVertex (arrowVertexEquiv Y w) 1 = (arrowEndpoint Y 1).app (op ⦋0⦌) w := by
  have h := congrArg SSet.yonedaEquiv (edgeVertex_δ_zero (arrowVertexEquiv Y w))
  rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_const, ← arrowVertexEdge_edge_eq] at h
  exact h.symm.trans (arrowVertexEdge w).tgt_eq

/-- The probe factor in the native target slice is the literal edge
between the two product targets. Both the original probe and this edge
are read back after the target counit square is transposed. -/
theorem targetCounitChart_probeFactor
    {Y : SSet.{v + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{v, v + 1} Y)
    (F : Y _⦋0⦌) (r : Y ⟶ sliceOver F) (σ : Y ⟶ arrowPointComma F)
    (hs : σ ≫ arrowPointCommaSlice F = r) (hb : σ ≫ arrowPointCommaBase F = 𝟙 Y)
    (u₁ : (Δ[1] : SSet.{v + 1}) ⟶ Y)
    (hu₁ : HigherToposTheory.IsCartesianEdge (arrowEndpoint Y 1) (u₁ ≫ σ ≫ arrowPointCommaEval F)) :
    let α := u₁ ≫ r ≫ sliceProj F
    let R := u₁ ≫ σ ≫ arrowPointCommaEval F
    let a := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ R)
    let T := (arrowEndpoint Y 0).app (op ⦋0⦌) a
    let W := (arrowEndpoint Y 1).app (op ⦋0⦌) a
    let f := arrowVertexEdge a
    ∃ (hT : edgeVertex α 1 = T) (hW : edgeVertex u₁ 1 = W),
      ∀ {G : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 1) ⟶
        simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm f.edge) 0)},
        (slicePullbackCorrespondence (SSet.yonedaEquiv.symm f.edge)).IsAssociatedRight G →
        Nonempty (mk (overcategoryVertex ((edgeOfMap α).ofEq rfl hT)) ≅
          mk ((typedSlicePullback f G).app (op ⦋0⦌)
            (overcategoryVertex ((edgeOfMap u₁).ofEq rfl hW)))) := by
  intro α R a T W f
  obtain ⟨hV, h₁, h₀, hPB⟩ := targetCounitChart_probeBasePullback hY F r σ hs hb u₁ hu₁
  let V := arrowTranspose R
  let w₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ V)
  let w₁ := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ V)
  have hFaces := arrowSquare_target_faces f hV
  have hT : edgeVertex α 1 = T :=
    ((congrArg (fun m : (Δ[1] : SSet.{v + 1}) ⟶ Y ↦ edgeVertex m 1) h₀).symm.trans
      (arrowVertexEquiv_target w₀)).trans hFaces.1
  have hW : edgeVertex u₁ 1 = W :=
    ((congrArg (fun m : (Δ[1] : SSet.{v + 1}) ⟶ Y ↦ edgeVertex m 1) h₁).symm.trans
      (arrowVertexEquiv_target w₁)).trans hFaces.2
  refine ⟨hT, hW, fun hG ↦ ?_⟩
  have h := hPB hG
  have hx := arrowVertexInSliceOfEq_eq_edgeOfMap w₀ α h₀ hFaces.1 hT
  have hy := arrowVertexInSliceOfEq_eq_edgeOfMap w₁ u₁ h₁ hFaces.2 hW
  rw [← hx, ← hy]
  exact h


end

end HigherToposTheory
