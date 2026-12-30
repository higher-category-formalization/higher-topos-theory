module
public import HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
public import HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
public import HigherToposTheory.Chapter3.SharpMappingColimitComparison
import all HigherToposTheory.Chapter3.MarkedCanonicalCartesianPullbackPasting
import all HigherToposTheory.Chapter3.MarkedSharpSliceAttachmentDetection
import all HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
import all HigherToposTheory.Chapter3.MarkedCartesianBaseChangeQuillen
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import Mathlib.CategoryTheory.Functor.OfSequence

section
open CategoryTheory HomotopicalAlgebra Limits SSet
universe u
namespace HigherToposTheory
open MarkedSSet
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {E : ℕ ⥤ SSet.{u}} (c : Cocone E)

private abbrev sequentialBaseLeg (n : ℕ) := c.ι.app n

private abbrev sequentialBaseStep (n : ℕ) := E.map (homOfLE (Nat.le_succ n))

private theorem sequentialBaseStep_comp (n : ℕ) :
    sequentialBaseStep (E := E) n ≫ sequentialBaseLeg c (n + 1) = sequentialBaseLeg c n :=
  (c.ι.naturality (homOfLE (Nat.le_succ n))).trans (Category.comp_id _).symm

private def sequentialBaseSliceCocone : Cocone (Over.lift E c.ι) where
  pt := Over.mk (𝟙 c.pt)
  ι := {
    app n := Over.homMk (c.ι.app n) (Category.comp_id _)
    naturality _ _ f :=
      Over.OverMorphism.ext ((c.ι.naturality f).trans (Category.comp_id _).symm) }

private def sequentialBaseMarkedSourceCocone (X : MarkedSSetOver c.pt) :
    Cocone (Over.lift E c.ι ⋙ sharpMappingSource X) where
  pt := X
  ι := ((sharpMappingSource X).mapCocone (sequentialBaseSliceCocone c)).ι ≫
    (Functor.const ℕ).map (sharpMappingSourceTopIso X).hom

private def isColimit_sequentialBaseMarkedSourceCocone
    (X : MarkedSSetOver c.pt) (hc : IsColimit c) :
    IsColimit (sequentialBaseMarkedSourceCocone c X) := by
  let S := sharpMappingSource X
  let : PreservesColimitsOfShape ℕ S := sharpMappingSource_preservesColimitsOfShape X
  have h : IsColimit (sequentialBaseSliceCocone c) := isColimitOfReflects (Over.forget c.pt) hc
  exact IsColimit.ofIsoColimit (isColimitOfPreserves S h)
    (Cocone.ext (sharpMappingSourceTopIso X) (fun _ ↦ rfl))

private theorem sequentialBaseMarkedSourceCocone_ι_left (X : MarkedSSetOver c.pt) (n : ℕ) :
    ((sequentialBaseMarkedSourceCocone c X).ι.app n).left =
      sharpMappingPullbackToOriginal X (sequentialBaseLeg c n) :=
  sharpMappingSource_map_top X (sequentialBaseLeg c n)

private abbrev sequentialBaseStagePull (X : MarkedSSetOver c.pt) (n : ℕ) :=
  sharpMappingPullback X (sequentialBaseLeg c n)

private abbrev sequentialBaseStagePasting (X : MarkedSSetOver c.pt) (n : ℕ) :=
  canonicalPullbackPasting (sequentialBaseLeg c (n + 1)) (sequentialBaseStep (E := E) n)
    (sequentialBaseLeg c n) (sequentialBaseStep_comp c n) X

private def sequentialSliceStageMap {X Y : MarkedSSetOver c.pt} (n : ℕ)
    (f : sequentialBaseStagePull c X n ⟶ sequentialBaseStagePull c Y n) :
    (Over.lift E c.ι ⋙ sharpMappingSource X).obj n ⟶ (Over.lift E c.ι ⋙ sharpMappingSource Y).obj n :=
  (sharpMappingSourceIso X (sequentialBaseLeg c n)).hom ≫
    (markedCartesianBasePush (sequentialBaseLeg c n)).map f ≫
    (sharpMappingSourceIso Y (sequentialBaseLeg c n)).inv

private theorem sequentialSliceStageMap_left {X Y : MarkedSSetOver c.pt} (n : ℕ)
    (f : sequentialBaseStagePull c X n ⟶ sequentialBaseStagePull c Y n) :
    (sequentialSliceStageMap c n f).left = f.left := by
  change 𝟙 _ ≫ f.left ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]

private theorem sequentialSliceStageMap_natural {X Y : MarkedSSetOver c.pt}
    (n : ℕ) (f : sequentialBaseStagePull c X n ⟶ sequentialBaseStagePull c Y n)
    (g : sequentialBaseStagePull c X (n + 1) ⟶ sequentialBaseStagePull c Y (n + 1))
    (h : (sequentialBaseStagePasting c X n).hom ≫ sharpPullbackMap g (sequentialBaseStep (E := E) n) =
      f ≫ (sequentialBaseStagePasting c Y n).hom) :
    (Over.lift E c.ι ⋙ sharpMappingSource X).map (homOfLE (Nat.le_succ n)) ≫ sequentialSliceStageMap c (n + 1) g =
      sequentialSliceStageMap c n f ≫ (Over.lift E c.ι ⋙ sharpMappingSource Y).map (homOfLE (Nat.le_succ n)) := by
  let i := sequentialBaseStep (E := E) n
  let q := sequentialBaseLeg c (n + 1)
  let a := sequentialBaseLeg c n
  let w := sequentialBaseStep_comp c n
  let x := sharpMappingPullbackTo X q i w
  let y := sharpMappingPullbackTo Y q i w
  let s := sharpMappingPullbackToOriginal (sharpMappingPullback Y q) i
  let k := sharpPullbackMap g i
  let ex := (sequentialBaseStagePasting c X n).hom
  let ey := (sequentialBaseStagePasting c Y n).hom
  have hl : (ex.left ≫ k.left) ≫ s = x ≫ g.left :=
    (Category.assoc _ _ _).trans
      ((congrArg (ex.left ≫ ·) (sharpPullbackMap_fst g i)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ g.left) (canonicalPullbackPasting_fst q i a w X))))
  have hr : (f.left ≫ ey.left) ≫ s = f.left ≫ y :=
    (Category.assoc _ _ _).trans (congrArg (f.left ≫ ·) (canonicalPullbackPasting_fst q i a w Y))
  have hh := congrArg (fun u : sequentialBaseStagePull c X n ⟶ sharpMappingPullback (sharpMappingPullback Y q) i ↦
    u.left ≫ s) h
  apply Over.OverMorphism.ext
  change ((sharpMappingSource X).map (Over.homMk i w : Over.mk a ⟶ Over.mk q)).left ≫
      (sequentialSliceStageMap c (n + 1) g).left =
    (sequentialSliceStageMap c n f).left ≫
      ((sharpMappingSource Y).map (Over.homMk i w : Over.mk a ⟶ Over.mk q)).left
  rw [sequentialSliceStageMap_left, sequentialSliceStageMap_left, sharpMappingSource_map_left, sharpMappingSource_map_left]
  exact hl.symm.trans (hh.trans hr)

/-- Coherent actual maps on the canonical marked pullbacks glue on
the original countable simplicial colimit and retain the exact stage
maps. If those maps are Cartesian equivalences, the glued map is too. -/
private theorem exists_cartesianEquivalence_of_sequentialPullbackMaps
    (hc : IsColimit c)
    (hmono : ∀ n, Mono (sequentialBaseStep (E := E) n))
    {X Y : MarkedSSetOver c.pt}
    (f : ∀ n, sequentialBaseStagePull c X n ⟶ sequentialBaseStagePull c Y n)
    (hf : ∀ n, IsCartesianEquivalence (f n))
    (h : ∀ n, (sequentialBaseStagePasting c X n).hom ≫
        sharpPullbackMap (f (n + 1)) (sequentialBaseStep (E := E) n) =
      f n ≫ (sequentialBaseStagePasting c Y n).hom) :
    ∃ k : X ⟶ Y, IsCartesianEquivalence k ∧ ∀ n, sharpPullbackMap k (sequentialBaseLeg c n) = f n := by
  let a : Over.lift E c.ι ⋙ sharpMappingSource X ⟶ Over.lift E c.ι ⋙ sharpMappingSource Y :=
    NatTrans.ofSequence (fun n ↦ sequentialSliceStageMap c n (f n)) (fun n ↦
      sequentialSliceStageMap_natural c n (f n) (f (n + 1)) (h n))
  let CX := sequentialBaseMarkedSourceCocone c X
  let CY := sequentialBaseMarkedSourceCocone c Y
  let hX := isColimit_sequentialBaseMarkedSourceCocone c X hc
  let hY := isColimit_sequentialBaseMarkedSourceCocone c Y hc
  let k := hX.desc ((Cocone.precompose a).obj CY)
  have hk (n : ℕ) : CX.ι.app n ≫ k = a.app n ≫ CY.ι.app n := hX.fac _ n
  have hw (W : MarkedSSetOver c.pt) (n : ℕ) :
      cofibrationsOver c.pt ((Over.lift E c.ι ⋙ sharpMappingSource W).map (homOfLE (Nat.le_succ n))) := by
    let i : (Over.lift E c.ι).obj n ⟶ (Over.lift E c.ι).obj (n + 1) :=
      (Over.lift E c.ι).map (homOfLE (Nat.le_succ n))
    have hi : Mono i.left := hmono n
    change MarkedSSet.cofibrations ((sharpMappingSource W).map i).left
    rw [MarkedSSet.cofibrations_eq_monomorphisms]
    exact mono_sharpMappingSource_map_left W i hi
  have ha (n : ℕ) : IsCartesianEquivalence (a.app n) := by
    let x := sharpMappingSourceIso X (sequentialBaseLeg c n)
    let y := sharpMappingSourceIso Y (sequentialBaseLeg c n)
    let D := cartesianEquivalences c.pt
    exact D.comp_mem _ _ (isCartesianEquivalence_of_isIso x.hom) (D.comp_mem _ _
      (isCartesianEquivalence_markedCartesianBasePush (sequentialBaseLeg c n) (f n) (hf n)) (isCartesianEquivalence_of_isIso y.inv))
  refine ⟨k, isCartesianEquivalence_of_markedSliceNatColimitComparison a hX hY k hk (hw X) (hw Y) ha, fun n ↦ ?_⟩
  let u := sequentialBaseLeg c n
  let g := sharpPullbackMap k u
  have hl : sharpMappingPullbackToOriginal X u ≫ k.left = (f n).left ≫ sharpMappingPullbackToOriginal Y u := by
    have hh := congrArg (fun v : (Over.lift E c.ι ⋙ sharpMappingSource X).obj n ⟶ Y ↦ v.left) (hk n)
    change (CX.ι.app n).left ≫ k.left = (sequentialSliceStageMap c n (f n)).left ≫ (CY.ι.app n).left at hh
    rw [sequentialSliceStageMap_left, sequentialBaseMarkedSourceCocone_ι_left,
      sequentialBaseMarkedSourceCocone_ι_left] at hh
    exact hh
  apply Over.OverMorphism.ext
  apply (sharpMappingPullback_isPullback Y u).hom_ext
  · exact (sharpPullbackMap_fst k u).trans hl
  · exact (Over.w g).trans (Over.w (f n)).symm

end
end HigherToposTheory
