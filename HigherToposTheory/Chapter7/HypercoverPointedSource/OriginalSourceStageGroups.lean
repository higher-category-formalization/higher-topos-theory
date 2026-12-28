module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalRawPathReadback
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalSourceRefinement
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.HomotopyGroupsUniverseLift
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences

/-! The raw positive group and the original completed stage group are
identified by the actual literal stage map. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HypercoverColimit

open CategoryTheory Limits MonoidalClosed Opposite SSet HomotopicalAlgebra
open LocalModelStructure
open scoped SSet.modelCategoryQuillen

universe u

variable {J : Type u} [SmallCategory J]

/-- In the Kan coefficient case used by Hoyois, the actual mapping complex is Kan. -/
theorem kanComplex_constColimitMappingSpace (U : J ⥤ SSet.{u}) (T : SSet.{u}) [KanComplex T] :
    (simplicialPresheafMappingSpace U ((Functor.const J).obj T)).KanComplex :=
  isFibrant_of_fibration (colimitMappingIso U T).hom

end HigherToposTheory.HypercoverColimit

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero

open HypercoverIndex HoyoisLocalizedComparison SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))

private abbrev rawSourceStage := simplicialPresheafMappingSpace a.obj.left (constantCoefficient K.obj)
private abbrev actualSourceStage :=
  (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj

private theorem rawSourceStage_kan : (rawSourceStage K a).KanComplex := by
  let := K.property
  exact HypercoverColimit.kanComplex_constColimitMappingSpace a.obj.left K.obj

private theorem rawSourceToStage_geometric :
    simplicialGeometricWeakEquivalences (rawToStage (largeStrictDiagram_stage K a)) := by
  let W := simplicialGeometricWeakEquivalences.{u+1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u+1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let d := exInfinityUnit.app (rawSourceStage K a)
  let e := kanLiftChart (largeStrictDiagram_stage K a)
  let : IsIso e := by dsimp only [e, kanLiftChart]; infer_instance
  have hd : simplicialGeometricWeakEquivalences d :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map d).2
      (isIso_toKanHomotopyCategory_map_exInfinityUnit _)
  exact (W.postcomp_iff _ e (W.of_isIso e)).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff d).2 hd)

private abbrev literalVertex (v : a.obj.left ⟶ constantCoefficient K.obj) :
    (rawSourceStage K a) _⦋0⦌ :=
  simplicialPresheafMappingVertexEquiv _ _ v

/-- Complete the original raw mapping complex and use its exact lifted
Kan chart, at the literal image of the chosen raw point. -/
def originalSourceStageGroupEquiv (v : a.obj.left ⟶ constantCoefficient K.obj) (n : ℕ) :
    SimplicialHomotopyGroup (rawSourceStage K a) (n + 1) (literalVertex K a v) ≃
      SimplicialHomotopyGroup (actualSourceStage K a) (n + 1) (originalComparisonStagePoint K a v) := by
  let : (rawSourceStage K a).KanComplex := rawSourceStage_kan K a
  let : ((SSet.uliftFunctor.{u+1,u}).obj (rawSourceStage K a)).KanComplex :=
    (kanComplex_ulift_iff _).2 inferInstance
  let : (actualSourceStage K a).KanComplex := (spaces.vertexEquiv _).property
  let d : (SSet.uliftFunctor.{u+1,u}).obj (rawSourceStage K a) ⟶ actualSourceStage K a :=
    rawToStage (largeStrictDiagram_stage K a)
  have hd : HasSimplicialHomotopyInverse d :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan d).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map d).1
        (rawSourceToStage_geometric K a))
  exact (Equiv.ofBijective (uliftMap (rawSourceStage K a) (n + 1) (literalVertex K a v))
    (bijective_uliftMap _ _ _)).trans
      (Equiv.ofBijective (map d (originalComparisonStagePoint K a v) (rawPoint_in_stage K v))
        (map_bijective_of_hasSimplicialHomotopyInverse hd _ _))

theorem originalSourceStageGroupEquiv_apply (v : a.obj.left ⟶ constantCoefficient K.obj) (n : ℕ)
    (x : SimplicialHomotopyGroup (rawSourceStage K a) (n + 1) (literalVertex K a v)) :
    originalSourceStageGroupEquiv K a v n x =
      map (rawToStage (largeStrictDiagram_stage K a)) (originalComparisonStagePoint K a v)
        (rawPoint_in_stage K v) (uliftMap _ _ (literalVertex K a v) x) := rfl

end
end HigherToposTheory.HoyoisEquivalenceRecognition
