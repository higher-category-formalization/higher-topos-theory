module

import HigherToposTheory.Chapter6.Hypercoverings
import HigherToposTheory.Chapter6.InfinityToposCountableLimits
import HigherToposTheory.Chapter6.InfinityToposDescentAmbient
import all HigherToposTheory.Chapter6.CoequalizerSimplicialResolution
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import all Examples.PresheafSequentialColimits

/-!
# A countable limit in the presheaf ∞-topos on a point

Use the identity localization and the actual chain of inclusions of finite
sets from `Examples.PresheafSequentialColimits`.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open CartesianMonoidalCategory (fst lift)
open LeanFormalizations.Quasicategories
  (rightMappingSpaceMap_id rightMappingSpacePostcompose toKanHomotopyCategory)
open scoped Simplicial

namespace InfinityToposCountableLimitsExamples

noncomputable section

-- The identity unit calculation of `Examples.EnrichedHomotopyAdjunction`,
-- here with the presheaf quasicategory in place of the walking arrow.
private theorem id_adjunction (X : SSet.{1}) [X.Quasicategory] :
    IsQuasicategoryLeftAdjoint (𝟙 X) (𝟙 X) := by
  let η : AdjunctionUnitTransformation (𝟙 X) (𝟙 X) :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (fst X Δ[1])
      (SSet.ι₀_fst X) ((SSet.ι₁_fst X).trans (Category.id_comp (𝟙 X)).symm)
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η, ?_⟩
  let : X.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  intro x y
  have he : η.component x = Edge.id x := by
    apply Edge.ext
    apply SSet.yonedaEquiv.symm.injective
    rw [η.component_yoneda]
    change lift (SSet.const x) (𝟙 Δ[1]) ≫ fst X Δ[1] = SSet.yonedaEquiv.symm (Edge.id x).edge
    rw [CartesianMonoidalCategory.lift_fst, Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm,
      SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  change IsIso (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap (𝟙 X.op)
      (opObjEquiv.symm y) (opObjEquiv.symm x) ≫
      rightMappingSpacePostcompose (opObjEquiv.symm y) (opEdge (η.component x))))
  rw [he, opEdge_id, rightMappingSpaceMap_id, Category.id_comp]
  change IsIso (toKanHomotopyCategory.map
    (rightMappingSpacePostcompose (X := X.op) (opObjEquiv.symm y) (Edge.id (opObjEquiv.symm x))))
  rw [rightMappingSpacePostcompose_id_in_homotopyCategory]
  infer_instance

private abbrev P := PresheafAmbient.presheaves.{0, 1} Δ[0]

private theorem point_topos : IsInfinityTopos.{0, 1} P := by
  refine ⟨Δ[0], inferInstance, 𝟙 P, 𝟙 P, id_adjunction P, ?_, ?_, Cardinal.aleph0, ?_⟩
  · apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    intro x y
    rw [rightMappingSpaceMap_id]
    exact hasSimplicialHomotopyInverse_of_isIso _
  · let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 _)
  · refine ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0, ?_, ?_⟩
    · intro K hK _ d
      exact presheaves_admitsSmallColimits.{0, 1} Δ[0] d
    · intro K hK _ c hc
      exact hc

open PresheafSequentialColimitsExamples

private abbrev K := nerve (ULift.{1} ℕ)

private def diagram : K ⟶ P := finitePresheaves ≫ (uliftFunctorSelfIso _).inv

/-- The limit cone still restricts to the distinct empty and singleton presheaves. -/
theorem moving_limit :
    ∃ c : simplicialLeftCone K ⟶ P, simplicialLeftConeDiagram.app K ≫ c = diagram ∧
      IsLimitDiagram c ∧
      (simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)) ≠
      (simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 1)) := by
  obtain ⟨c, hc, hlim⟩ := point_topos.admitsCountableLimits
    (AugmentedParallelPair.countablySmall_nerve (ULift.{1} ℕ)) diagram
  refine ⟨c, hc, hlim, ?_⟩
  rw [hc]
  exact fun h ↦ finitePresheaves_zero_ne_one (congrArg ULift.down h)

end

end InfinityToposCountableLimitsExamples
