module

import all HigherToposTheory.Chapter7.ClassicalEtaleSourceConeCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceCoefficientPoints
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents

/-! Read the strict coefficient action on the full and bounded original source apex. -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality HypercoverIndex HoyoisLocalizedComparison HoyoisDegreeZero
  HoyoisEquivalenceRecognition SliceClassification HypercoverDisplayedColimit

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)

private abbrev sourceApexAtVertex (Y : KanCat.{u}) :
    originalComparisonSource (J := J) (X := X) Y =
      (sourceCone (J := J) (X := X) Y).app (op ⦋0⦌) (simplicialRightConeVertex (largeComparisonIndex J X)) :=
  (spaceColimitFunctor_vertex (largeStrictDiagram Y)).2.2.trans (SSet.yonedaEquiv_comp _ _)

private def fullSourceApexCoefficient {Y Z : KanCat.{u}} (f : Y ⟶ Z) :=
  let H := sourceConeCoefficientHomotopy J X f
  let k := simplicialRightConeVertex (largeComparisonIndex J X)
  eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J X Y)) ≫
    homMk (homEdge H k) ≫ eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J X Z).symm)

private theorem fullSourceApexCoefficient_leg {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : Index (ObjectClass.split J X)) :
    homMk (originalComponentLeg Y a) ≫ fullSourceApexCoefficient J X f =
      homMk (strictStageCoefficient f a) ≫ homMk (originalComponentLeg Z a) := by
  let H := sourceConeCoefficientHomotopy J X f
  let T := largeComparisonIndex J X
  let j := originalLiftedStage a
  let i := simplicialRightConeDiagram.app T
  let r := rightConeEdge j
  let B := fullSourceCoefficientHomotopy J X f
  have h := functionSpaceEdgeValue_naturality (natTransEdge H) r
  have hval (k : (simplicialRightCone T) _⦋0⦌) :
      homMk (functionSpaceEdgeValue (natTransEdge H) k) = homMk (homEdge H k) := by
    rw [← stageValueHom_edge]
    exact stageValueHom_homotopy H k
  rw [hval, hval] at h
  have hB : (homEdge H (i.app (op ⦋0⦌) j)).edge = (homEdge B j).edge := by
    rw [← homEdge_homotopyPrecomp]
    have hB := spaceColimitConeHomotopy_base_h B
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, homEdge_yoneda]
    exact congrArg (CartesianMonoidalCategory.lift (SSet.const j) (𝟙 (Δ[1] : SSet.{u+2})) ≫ ·) hB
  rw [originalComponentLeg_eq_spaceColimitLeg, originalComponentLeg_eq_spaceColimitLeg]
  apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J X Z)))).1
  have hleg (K : KanCat.{u}) :
      homMk (spaceColimitLeg (largeStrictDiagram K) j) ≫
          eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J X K)) =
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg (fun d ↦ d.app (op ⦋0⦌) j) (sourceCone_base K)).symm) ≫ homMk (r.map (sourceCone K)) := by
    have he : (r.map (sourceCone K)).edge = (spaceColimitLeg (largeStrictDiagram K) j).edge :=
      (spaceColimitLeg_edge (largeStrictDiagram K) j).symm
    have h := eqToHom_homMk_eqToHom _ _ he (congrArg HomotopyCategory.mk
      (congrArg (fun d ↦ d.app (op ⦋0⦌) j) (sourceCone_base K)).symm)
      (congrArg HomotopyCategory.mk (sourceApexAtVertex J X K).symm)
    have h' := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (sourceApexAtVertex J X K))) h
    simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using h'.symm
  simp only [fullSourceApexCoefficient, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  change homMk (r.map (sourceCone Y)) ≫ homMk (homEdge H (simplicialRightConeVertex T)) =
    homMk (homEdge H (i.app (op ⦋0⦌) j)) ≫ homMk (r.map (sourceCone Z)) at h
  rw [reassoc_of% (hleg Y), hleg Z, h]
  have ht := eqToHom_homMk_eqToHom _ _ hB.symm
    (congrArg HomotopyCategory.mk
      (congrArg (fun d ↦ d.app (op ⦋0⦌) j) (sourceCone_base Y)))
    (congrArg HomotopyCategory.mk
      (congrArg (fun d ↦ d.app (op ⦋0⦌) j) (sourceCone_base Z)).symm)
  have ht' := congrArg (fun m ↦ eqToHom (congrArg HomotopyCategory.mk
      (congrArg (fun d ↦ d.app (op ⦋0⦌) j) (sourceCone_base Y)).symm) ≫
        m ≫ homMk (r.map (sourceCone Z))) ht
  change _ = homMk (homEdge B j) ≫ _ ≫ _
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at ht'
  exact ht'.symm

end

end HigherToposTheory.HoyoisTestSpaceNaturality
