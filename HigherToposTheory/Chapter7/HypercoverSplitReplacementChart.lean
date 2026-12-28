module

public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
public import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ReplacementComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import HigherToposTheory.Chapter5.FiniteKanHomotopyClasses
import HigherToposTheory.Chapter7.HeytingVanishing
import HigherToposTheory.Chapter6.PullbackStableSaturationRepresentedComponents
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

/-! The literal replacement point and augmentation coordinates of the
original split comparison. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HoyoisLocalizedComparison HypercoverIndex LocalModelStructure
open HypercoverFiniteRefinement (representableSSet)
open PullbackStableSaturation

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}
private abbrev Replacement := localCoefficient M dM K.obj

include hMcof hMw in
/-- A literal coefficient point and the restricted global replacement point
are joined by an edge on the original augmentation. -/
theorem exists_splitStrictReplacementPath (a : Index (ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj) :
    ∃ p : (simplicialPresheafMappingSpace (representableSSet X) (Replacement M dM K)) _⦋0⦌,
      Nonempty (Edge (simplicialPresheafMappingVertexEquiv _ _ (v ≫ coefficientUnit M dM K.obj))
        ((simplicialPresheafMappingPrecomp (Replacement M dM K) a.obj.hom).app (op ⦋0⦌) p)) := by
  let G := Replacement M dM K
  let k := simplicialPresheafMappingPrecomp G a.obj.hom
  let q := simplicialPresheafMappingVertexEquiv _ _ (v ≫ coefficientUnit M dM K.obj)
  obtain ⟨_, hA, hk⟩ := augmentation_isWeakEquivalence M hMcof hMw dM a K.obj
  let : (simplicialPresheafMappingSpace a.obj.left G).KanComplex := hA
  obtain ⟨c, hc⟩ := (bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hk)).2 (π₀.mk q)
  obtain ⟨p, rfl⟩ := π₀.mk_surjective c
  exact ⟨p, (piZero_mk_eq_iff_nonempty_edge _ _).1 (hc.symm.trans (mapπ₀_mk _ _))⟩

/-- The stage and global charts satisfy the canonical augmentation square
as a literal equality of simplicial maps. -/
theorem splitReplacementAugmentation_readback (a : Index (ObjectClass.split J X)) :
    rawReplacementToLarge (X := X) M dM K ≫ (spacesHom (originalStageAugmentation M dM K a)).hom =
      Lift.map (simplicialPresheafMappingPrecomp (Replacement M dM K) a.obj.hom) ≫ rawLocalStage M dM K a :=
  originalStageAugmentation_raw M dM K a

private theorem rawCompletionChart_weakEquivalence {Y : SSet.{u}} {x : spaces.{u + 1} _⦋0⦌}
    (h : x = spacesValueUniverseLift.{u}.app (op ⦋0⦌)
      (ULift.up (spaces.ofKan (completedKan Y)))) :
    simplicialGeometricWeakEquivalences (rawToStage h) := by
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let e := kanLiftChart h
  let : IsIso e := by dsimp only [e, kanLiftChart]; infer_instance
  exact (W.postcomp_iff _ e (W.of_isIso e)).2
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit _)))

/-- The canonical global chart takes the same strict replacement, followed
by the Book Ex∞ unit and the actual universe-lift chart. -/
theorem splitReplacementChart_weakEquivalence :
    simplicialGeometricWeakEquivalences (rawReplacementToLarge (X := X) M dM K) :=
  rawCompletionChart_weakEquivalence rfl

include hMcof hMw in
/-- The augmentation at a literal split hypercover is a weak equivalence on
the mounted Kan complexes. Its map is the edge of the canonical split mate. -/
theorem splitReplacementAugmentation_weakEquivalence (a : Index (ObjectClass.split J X)) :
    simplicialGeometricWeakEquivalences (spacesHom (originalStageAugmentation M dM K a)).hom := by
  let W := simplicialGeometricWeakEquivalences.{u + 1}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u + 1}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  apply (W.precomp_iff _ _ (splitReplacementChart_weakEquivalence (X := X) M dM K)).1
  rw [splitReplacementAugmentation_readback]
  exact W.comp_mem _ _
    ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (augmentation_isWeakEquivalence M hMcof hMw dM a K.obj).2.2)
    (rawCompletionChart_weakEquivalence (largeLocalDiagram_stage M dM K a))

end

end HigherToposTheory.HoyoisEquivalenceRecognition
