module

import HigherToposTheory.Chapter4.DiscreteOppositeInjective
import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
A two-object diagram in the discrete enrichment of the walking parallel pair.
The two cocones and the two cones differ on a parallel arrow. Restricting the
native Hom tests does not identify those arrows.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.DiscreteIndex HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial

namespace HigherToposTheory.Examples.DiscreteOppositeRestriction

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf SSet.{0}

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

private abbrev C := DiscreteSimplicialIndex WalkingParallelPair
private abbrev zero : C := ForgetEnrichment.of SSet.{0} WalkingParallelPair.zero
private abbrev one : C := ForgetEnrichment.of SSet.{0} WalkingParallelPair.one
private abbrev F : Discrete WalkingPair ⥤ C := pair zero one

private def leg (b : Bool) : zero ⟶ one :=
  ForgetEnrichment.homOf SSet.{0} (point (I := WalkingParallelPair)
    (if b then WalkingParallelPairHom.left else WalkingParallelPairHom.right))

private theorem leg_ne : leg false ≠ leg true := by
  intro h
  have h' := congrArg (fun f : zero ⟶ one ↦ SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet.{0} f)) h
  change WalkingParallelPairHom.right = WalkingParallelPairHom.left at h'
  cases h'

private def movingCocone (b : Bool) : Cocone F := BinaryCofan.mk (leg b) (𝟙 one)
private def movingCone (b : Bool) : Cone F := BinaryFan.mk (𝟙 zero) (leg b)

open StrictEnrichedCocone

private def rightLeg (b : Bool) : (one ⟶[SSet.{0}] one) ⟶ (zero ⟶[SSet.{0}] one) :=
  ((restrictOpposite (Discrete WalkingPair)).map ((homEquivBraidedUnit
    (EnrichedFunctorCategory.of ((ordinaryStrictCocone (movingCocone b)).homConeSource one))
    (EnrichedFunctorCategory.of (homConeTarget (F := discreteIndexEnriched F) one))).symm
      ((ordinaryStrictCocone (movingCocone b)).homCone one))).app (op ⟨WalkingPair.left⟩)

private theorem rightLeg_detects (b : Bool) :
    eHomEquiv SSet.{0} (𝟙 one) ≫ rightLeg b = eHomEquiv SSet.{0} (leg b) := by
  have h := restrictOpposite_homCone one (movingCocone b) (op ⟨WalkingPair.left⟩)
  change rightLeg b = eHomWhiskerRight SSet.{0} (leg b) one at h
  rw [h]
  conv => rhs; rw [← Category.comp_id (leg b), eHomEquiv_comp]
  rfl

/-- Precomposition in the restricted presheaf retains the original choice of arrow. -/
theorem restrictedRightLeg_ne : rightLeg false ≠ rightLeg true := by
  intro h
  apply leg_ne
  apply (eHomEquiv SSet.{0}).injective
  rw [← rightLeg_detects, h, rightLeg_detects]

private def leftLeg (b : Bool) : (zero ⟶[SSet.{0}] zero) ⟶ (zero ⟶[SSet.{0}] one) :=
  ((restrictDoubleOpposite (Discrete WalkingPair)).map ((homEquivBraidedUnit
    (EnrichedFunctorCategory.of ((ordinaryStrictCone (movingCone b)).opposite.homConeSource (op zero)))
    (EnrichedFunctorCategory.of (homConeTarget
      (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op zero)))).symm
        ((ordinaryStrictCone (movingCone b)).opposite.homCone (op zero)))).app ⟨WalkingPair.right⟩

private theorem leftLeg_detects (b : Bool) :
    eHomEquiv SSet.{0} (𝟙 zero) ≫ leftLeg b = eHomEquiv SSet.{0} (leg b) := by
  have h := restrictDoubleOpposite_homCone zero (movingCone b) ⟨WalkingPair.right⟩
  change leftLeg b = eHomWhiskerLeft SSet.{0} zero (leg b) at h
  rw [h]
  conv => rhs; rw [← Category.id_comp (leg b), eHomEquiv_comp]
  rfl

/-- Postcomposition in the restricted dual presheaf also retains the choice. -/
theorem restrictedLeftLeg_ne : leftLeg false ≠ leftLeg true := by
  intro h
  apply leg_ne
  apply (eHomEquiv SSet.{0}).injective
  rw [← leftLeg_detects, h, leftLeg_detects]

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local instance : HasTerminal (Presheaves
    (EnrichedCat.of SSet.{0} (DiscreteSimplicialIndex (Discrete WalkingPair)))) :=
  hasTerminal_nativePresheaves _

local instance : HasTerminal (Presheaves
    (EnrichedCat.of SSet.{0} (DiscreteSimplicialIndex (Discrete WalkingPair))ᵒᵖ)) :=
  hasTerminal_nativePresheaves _

local instance : HasTerminal (Presheaves (discreteSimplicialCategory (Cat.of (Discrete WalkingPair)))) :=
  hasTerminal_nativePresheaves _

local instance : HasTerminal (Presheaves
    (EnrichedCat.of SSet.{0} (discreteSimplicialCategory (Cat.of (Discrete WalkingPair)))ᵒᵖ)) :=
  hasTerminal_nativePresheaves _

/-- A native injective replacement of the right Hom diagram gives an actual
ordinary injectively fibrant replacement target for the moving example. -/
theorem rightHomReplacement (b : Bool) :
    ∃ R : InjectivePresheafReplacement (homConeTarget (F := discreteIndexEnriched F) one),
      IsInjectivelyFibrant ((restrictOpposite (Discrete WalkingPair)).obj
        (EnrichedFunctorCategory.of R.diagram)) ∧ rightLeg b ≠ rightLeg (!b) := by
  obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement (homConeTarget (F := discreteIndexEnriched F) one)
  refine ⟨R, (injectivelyFibrant_iff_restrictOpposite (Discrete WalkingPair) _).1 R.fibrant, ?_⟩
  cases b
  · exact restrictedRightLeg_ne
  · exact Ne.symm restrictedRightLeg_ne

/-- The native injective replacement of the left Hom diagram likewise restricts
to a genuinely injectively fibrant target without changing the input legs. -/
theorem leftHomReplacement (b : Bool) :
    ∃ R : InjectivePresheafReplacement
        (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op zero)),
      IsInjectivelyFibrant ((restrictDoubleOpposite (Discrete WalkingPair)).obj
        (EnrichedFunctorCategory.of R.diagram)) ∧ leftLeg b ≠ leftLeg (!b) := by
  obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement
    (homConeTarget (F := StrictEnrichedCone.oppositeDiagram (discreteIndexEnriched F)) (op zero))
  refine ⟨R, (injectivelyFibrant_iff_restrictDoubleOpposite (Discrete WalkingPair) _).1 R.fibrant, ?_⟩
  cases b
  · exact restrictedLeftLeg_ne
  · exact Ne.symm restrictedLeftLeg_ne

end

end HigherToposTheory.Examples.DiscreteOppositeRestriction
