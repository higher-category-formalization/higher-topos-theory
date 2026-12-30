module

import HigherToposTheory.Chapter6.EtaleCoequalizerGroupoidReduction
import HigherToposTheory.Chapter6.LTopEtaleDuality
import HigherToposTheory.Chapter6.ToposSectionProperties

/-! HTT 6.3.5.13 (b″), pp. 625–626. The shifted Cartesian section argument
must supply the object U, the equivalence X₀ ≃ X/U and its compatibility
with evaluation at zero. Here we use these data on the prescribed augmentation.
For the shift see Keima Akasaka (@Yonoha), Hub #4060, comment 8021263839. -/

open CategoryTheory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.EtaleSliceFibration HigherToposTheory.AugmentedParallelPair
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

private def SliceComparison {X X₀ : SSet.{u + 1}} (f : X ⟶ X₀) : Prop :=
  ∃ (U : Δ[0] ⟶ X) (e : X₀ ⟶ simplicialOvercategory U)
    (p : X ⟶ simplicialOvercategory U),
    categoricalEquivalences e ∧
    IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection U) p ∧
    AreHomotopic (f ≫ e) p

private def ZeroComparison (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})) : Prop :=
  let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V)
  SliceComparison (edgeInverseImage (Edge.mk' (rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm a))))

private theorem groupoidZeroLeg
    (hSlice : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGroupoidObject (X ≫ rTopEt.{u}.ι) →
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → ZeroComparison V)
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    (hV : IsGeometricRealization (X ≫ rTopEt.{u}.ι) V) :
    SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V) ∈
      rTopEt.{u}.obj (op ⦋1⦌) := by
  let a := SSet.yonedaEquiv (augmentedSimplicialObjectAugmentation.{u + 2} ≫ V)
  let b := rTopOpToLTop.{u}.app (op ⦋1⦌) (opObjEquiv.symm a)
  refine (rTopOpToLTop_mem_lTopEt_iff (opObjEquiv.symm a)).1 ?_
  apply (edge_mem_lTopEt_iff (Edge.mk' b)).2
  obtain ⟨hY, hZ, hf⟩ := (mem_LTop_edge_iff b.1).1 b.2
  have := hY.quasicategory_ambient
  have := hZ.quasicategory_ambient
  refine (isEtaleLeftGeometricMorphism_iff_isEtaleInverseImage hY hZ _).2 ⟨⟨hf.1, ?_⟩, ?_⟩
  · exact (isLeftExact_iff_preservesFiniteLimits hY.exists_finiteLimitDiagram _).2
      (fun K hK c hc ↦ hf.2 K c hc)
  · obtain ⟨U, e, p, he, hp, hcompat⟩ := hSlice X V hX hV
    have := quasicategory_simplicialOvercategory U
    exact ⟨U, e, he, hp.of_areHomotopic_right hcompat.symm⟩

private theorem coequalizerLeg_of_zeroComparison
    (hRes : ∀ (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGeometricRealization (X ≫ rTopEt.{u}.ι) V → Nonempty (EtaleGroupoidResolution X V))
    (hSlice : ∀ (X' : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
      (V' : AugmentedSimplicialObjectIn (rTop.{u} : SSet.{u + 2})),
      IsGroupoidObject (X' ≫ rTopEt.{u}.ι) →
      IsGeometricRealization (X' ≫ rTopEt.{u}.ι) V' →
      ZeroComparison V')
    {U : AugmentedParallelPair.index.{u + 2} ⟶ (rTop.{u} : SSet.{u + 2})}
    (hU : AugmentedParallelPair.IsCoequalizerDiagram U)
    (hEt : Subcomplex.range (nerveMap positiveInclusion.{u + 2} ≫ U) ≤ rTopEt.{u}) :
    SSet.yonedaEquiv (augmentationIndex.{u + 2} ≫ U) ∈ rTopEt.{u}.obj (op ⦋1⦌) :=
  etaleCoequalizerLeg_of_etaleGroupoidRealizations hRes (groupoidZeroLeg hSlice) hU hEt

end HigherToposTheory
