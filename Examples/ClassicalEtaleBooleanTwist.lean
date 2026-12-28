module

import all Examples.ClassicalEtaleBooleanDetection
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all Examples.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovRadialTransport
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedBoundedApex
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedApexNaturality
import all HigherToposTheory.Chapter7.ClassicalEtaleChartedCoefficientInterval
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedConeHomotopy
import all HigherToposTheory.Chapter7.ClassicalEtaleLiftedEvaluationFamilyEdge
import all HigherToposTheory.Chapter7.ClassicalEtaleCoefficientSourceFamily
import all HigherToposTheory.Chapter7.ClassicalEtaleSourceIntervalReadback
import all HigherToposTheory.Chapter7.ClassicalEtaleRestrictedSourceAction
import all HigherToposTheory.Chapter7.HypercoverPointedSource.BoundedPointedSourceChart
import all HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison

/-! An admissible pointwise base equivalence twisted by the Boolean involution. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality HoyoisEquivalenceRecognition HoyoisTestSpaceNaturality
  HoyoisFullDHI SliceClassification

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

private theorem flip_equivalence : IsIso (homMk (spacesEdgeOfHom boolFlip)) := by
  have h : homMk (spacesEdgeOfHom boolFlip) ≫ homMk (spacesEdgeOfHom boolFlip) = 𝟙 _ := by
    rw [← homMk_spacesEdgeOfHom_comp, flip_flip, homMk_spacesEdgeOfHom_id]
  exact ⟨_, h, h⟩

private abbrev boolBaseVertex :=
  functionSpaceVertexEquiv _ _ (colimitConeDiagram (source movingBase boolTest))

private theorem exists_flipBase :
    ∃ e : Edge boolBaseVertex boolBaseVertex, IsIso (homMk e) ∧
      ∀ j, πEdge (colimitConeLeg (source movingBase boolTest) j) ≫ sourceApexMap movingBase boolFlip =
        πEdge (functionSpaceEdgeValue e j) ≫ πEdge (colimitConeLeg (source movingBase boolTest) j) := by
  let J := topology movingBase
  let x := ⊤_ (Site movingBase)
  let hx := terminalIsTerminal (C := Site movingBase)
  let k := liftedStrictCoefficient boolFlip
  obtain ⟨R, hR, hv⟩ := exists_coefficientSourceFamily J hx
  obtain ⟨H, hH, hc⟩ := coefficientSourceInterval_readback J hx boolFlip (k ≫ R)
    (by rw [Category.assoc, hR]) (fun b W h ↦ (congrArg (fun v ↦ R.app (op ⦋0⦌) v) h).trans (hv W))
  let T := D movingBase
  let i := simplicialRightConeDiagram.app T
  let F := homotopyPrecomp i H
  let L := R ≫ (MonoidalClosed.pre i).app spaces.{1}
  have he : coefficientInterval F = k ≫ L := by
    rw [← coefficientInterval_pre, hH, Category.assoc]
  refine ⟨natTransEdge F, ?_, ?_⟩
  · let := flip_equivalence
    let : ((SSet.uliftFunctor.{2,1}).obj spaces.{0}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    let := functorSimplicialSet_quasicategory T spaces.{1}
    have hi := ((homotopyCategoryULiftUp.{2} spaces.{0}) ⋙ mapHomotopyCategory L).map_isIso
      (homMk (spacesEdgeOfHom boolFlip))
    rw [CategoryTheory.Functor.comp_map, homotopyCategoryULiftUp_map, mapHomotopyCategory_map_homMk] at hi
    apply isIso_homMk_of_edge_eq _ _ _ hi
    have hk : SSet.yonedaEquiv k = (edgeULiftUp.{2} (spacesEdgeOfHom boolFlip)).edge := by
      unfold k liftedStrictCoefficient
      rw [SSet.yonedaEquiv_comp]
      change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (spacesEdgeOfHom boolFlip).edge)) = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hh := congrArg SSet.yonedaEquiv he
    rw [coefficientInterval, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, hk] at hh
    exact hh.symm
  · let : (BoundedMappingIndex J x).Quasicategory :=
      (quasicategory_ulift_iff _).2 (smallBoundedIndex_op_filtered (HypercoverIndex.ObjectClass.split J x)).1
    let : T.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
    have hq := boundedSourceCone_isColimit (J := J) (X := x) boolTest
    have ha := apexComponentsMap_of_coneHomotopy (T := T) hq H
    intro j
    have h := apexComponentsMap_leg (T := T) (r := source movingBase boolTest) hq (homMk (natTransEdge F)) j
    rw [stageValueHom_edge] at h
    rw [← sourceInterval_action movingBase boolFlip H hc]
    exact (congrArg (πEdge (colimitConeLeg (source movingBase boolTest) j) ≫ ·) ha.symm).trans h

private theorem exists_twistedBase :
    ∃ (e : BaseComparison movingBase boolTest) (he : IsIso (homMk e)),
      πEdge (originalApexComparison movingBase e he) =
        πEdge (chartedApex movingBase boolTest) ≫ sourceApexMap movingBase boolFlip := by
  let J := topology movingBase
  let x := ⊤_ (Site movingBase)
  let hx := terminalIsTerminal (C := Site movingBase)
  let S := fixedGlobalSectionsSiteData J
  let c := chartedBoundedSourceBaseEdge J hx S.I S.hIcof S.hIw S.dI boolTest
  let := chartedBoundedSourceBaseEdge_isIso J hx S.I S.hIcof S.hIw S.dI boolTest
  obtain ⟨s, hs, hleg⟩ := exists_flipBase
  let T := D movingBase
  let := functorSimplicialSet_quasicategory T spaces.{1}
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (homMk c ≫ homMk s)
  have hi : IsIso (homMk e) := by rw [he]; infer_instance
  refine ⟨e, hi, ?_⟩
  have ha := originalApexComparison_components_square movingBase c e
    (chartedApex movingBase boolTest) (originalApexComparison movingBase e hi)
    (chartedBoundedSourceApexEdge_leg J hx S.I S.hIcof S.hIw S.dI boolTest)
    (originalApexComparison_readsLegs movingBase e hi)
    (𝟙 _) (sourceApexMap movingBase boolFlip) (fun _ ↦ 𝟙 _)
    (fun j ↦ πEdge (functionSpaceEdgeValue s j)) (fun _ ↦ by simp) hleg
  rw [← Category.id_comp (πEdge (originalApexComparison movingBase e hi))]
  apply ha
  intro j
  have hj := congrArg (fun g ↦ stageValueHom g j) he
  rw [stageValueHom_comp, stageValueHom_edge, stageValueHom_edge, stageValueHom_edge] at hj
  rw [Category.id_comp, ← spacesπ₀.map_comp]
  exact congrArg spacesπ₀.map hj

/-- Every allowed cone lift of this base has the same twisted action on components. -/
private theorem permittedBooleanTwist :
    ∃ e : BaseComparison movingBase boolTest, IsIso (homMk e) ∧
      ∀ a : ApexComparison movingBase boolTest, ReadsOriginalLegs movingBase e a →
        πEdge a = πEdge (chartedApex movingBase boolTest) ≫ sourceApexMap movingBase boolFlip := by
  obtain ⟨e, he, h⟩ := exists_twistedBase
  exact ⟨e, he, fun a ha ↦ (originalApexComparison_component_unique movingBase e a _
    ha (originalApexComparison_readsLegs movingBase e he)).trans h⟩

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
