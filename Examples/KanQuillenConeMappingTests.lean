module

import HigherToposTheory.Chapter4.KanQuillenConeMappingTests
import all Examples.OriginalModelSmallColimits
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels

/-!
The pushout of `Two ← Point → Point` with right leg the identity is `Two`.
Precomposition into `Two` gives an injectively fibrant diagram on the
opposite span and an actual homotopy limit cone. Use this very cone as
input to the covariant test. Evaluating at identities detects the moving
point selection after each of the two tests.
-/

open CategoryTheory Category EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.KanQuillenConeMappingTests

noncomputable section

open HigherToposTheory.Examples.OriginalModelSmallColimits
  (Point Two leg movingSpan movingSpan_leg_ne movingSpan_isCofibrant movingSpan_projectiveCofibrant)

attribute [local instance] nativeKanOrdinaryEnrichment nativeKanModel

private def movingPushout (b : Bool) : Cocone (movingSpan b) :=
  PushoutCocone.mk (𝟙 Two) (leg b) ((comp_id _).trans (id_comp _).symm)

private def pushoutIsColimit (b : Bool) : IsColimit (movingPushout b) := by
  refine PushoutCocone.IsColimit.mk _ (fun s ↦ s.inl) (fun s ↦ id_comp _) ?_ ?_
  · intro s
    exact s.condition.trans (id_comp _)
  · intro s m h _
    exact (id_comp m).symm.trans h

private theorem comparison (b : Bool) : WeakEquivalence (colimit.desc _ (movingPushout b)) := by
  let e := (colimit.isColimit _).coconePointUniqueUpToIso (pushoutIsColimit b)
  exact inferInstanceAs (WeakEquivalence e.hom)

private abbrev pre := (eHomFunctor SSet.{0} SSet.{0}).flip.obj Two

private abbrev movingLimit (b : Bool) := pre.mapCone (movingPushout b).op

/-- The precomposition test on the supplied pushout gives a homotopy limit. -/
theorem precompositionTest (b : Bool) : IsHomotopyLimit (movingLimit b) :=
  isHomotopyLimit_kanQuillen_contravariantHom (movingSpan_projectiveCofibrant b)
    (movingPushout b) (comparison b) Two

private theorem injective (b : Bool) : IsInjectivelyFibrant ((movingSpan b).op ⋙ pre) := by
  let : ModelCategory (WalkingSpan ⥤ SSet.{0}) := projectiveKanQuillenModelCategory WalkingSpan
  let : IsCofibrant (movingSpan b) := movingSpan_isCofibrant b
  obtain ⟨T, hT⟩ := isSimplicialModelCategory_kanQuillen.{0}
  exact (T.isQuillenAdjunction_oppositeCotensor Two hT).isInjectivelyFibrant_comp
    (isInjectivelyFibrant_op_of_projectiveCofibrant
      (projectiveKanQuillenModelCategory_fibrations WalkingSpan)
      (projectiveKanQuillenModelCategory_weakEquivalences WalkingSpan) (movingSpan b))

private abbrev EndTwo := pre.obj (op Two)
private abbrev post := enrichedHomFunctor SSet.{0} SSet.{0} EndTwo

/-- Apply the covariant test to the preceding moving homotopy limit itself. -/
theorem postcompositionTest (b : Bool) : IsHomotopyLimit (post.mapCone (movingLimit b)) := by
  obtain ⟨T, hT⟩ := isSimplicialModelCategory_kanQuillen.{0}
  let := kanIsCofibrant Two
  let : IsFibrant (movingLimit b).pt := (T.enrichedModelTensors hT).hom_isFibrant (X := Two) (Y := Two)
  exact isHomotopyLimit_kanQuillen_covariantHom (injective b) (movingLimit b)
    (precompositionTest b) EndTwo

private abbrev preLeg (b : Bool) : EndTwo ⟶ pre.obj (op Point) :=
  (movingLimit b).π.app (op .right)

private theorem preLeg_value (b : Bool) :
    eHomEquiv SSet.{0} (𝟙 Two) ≫ preLeg b = eHomEquiv SSet.{0} (leg b) := by
  conv => rhs; rw [← comp_id (leg b), eHomEquiv_comp]
  rfl

/-- The original point can be recovered by applying the Hom leg to the identity. -/
theorem preLeg_ne : preLeg false ≠ preLeg true := by
  intro h
  apply movingSpan_leg_ne
  change leg false = leg true
  apply (eHomEquiv SSet.{0}).injective
  rw [← preLeg_value, ← preLeg_value, h]

private abbrev postLeg (b : Bool) :
    post.obj EndTwo ⟶ post.obj (pre.obj (op Point)) :=
  (post.mapCone (movingLimit b)).π.app (op .right)

private theorem postLeg_value (b : Bool) :
    eHomEquiv SSet.{0} (𝟙 EndTwo) ≫ postLeg b = eHomEquiv SSet.{0} (preLeg b) := by
  conv => rhs; rw [← id_comp (preLeg b), eHomEquiv_comp]
  rfl

/-- Postcomposition still distinguishes the two actual legs. -/
theorem postLeg_ne : postLeg false ≠ postLeg true := by
  intro h
  apply preLeg_ne
  apply (eHomEquiv SSet.{0}).injective
  rw [← postLeg_value, ← postLeg_value, h]

end

end HigherToposTheory.Examples.KanQuillenConeMappingTests
