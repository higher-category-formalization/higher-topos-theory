module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.CoherentComponentTransitions
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Every component of the original completed stage has a literal point. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison HoyoisDegreeZero LocalModelStructure StrictHypercoverMapping

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}

/-- Every component at an original completed stage contains a strict
coefficient point through the specified chart. -/
theorem originalSourcePoint_surjective_components (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    Function.Surjective fun v : a.obj.left ⟶ constantCoefficient K.obj =>
      π₀.mk (originalComparisonStagePoint K a v) := by
  intro d
  let D := simplicialPresheafMappingSpace a.obj.left (constantCoefficient K.obj)
  let L := SSet.uliftFunctor.{u + 1, u}
  let stageEq := largeStrictDiagram_stage K a
  let m : L.obj D ⟶ (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj :=
    rawToStage stageEq
  have hweq : simplicialGeometricWeakEquivalences m :=
    simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit D)))
      (simplicialGeometricWeakEquivalences.of_isIso (kanLiftChart stageEq))
  obtain ⟨c, hcd⟩ := (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory m
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hweq)).2 d
  obtain ⟨c, rfl⟩ := π₀.mk_surjective c
  let e := simplicialPresheafMappingVertexEquiv a.obj.left (constantCoefficient K.obj)
  refine ⟨e.symm c.down, ?_⟩
  change π₀.mk (m.app (op ⦋0⦌) (ULift.up (e (e.symm c.down)))) = d
  rw [Equiv.apply_symm_apply]
  exact (mapπ₀_mk m c).symm.trans hcd

end

end HigherToposTheory.HoyoisEquivalenceRecognition
