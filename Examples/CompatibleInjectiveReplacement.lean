module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.CompatibleInjectiveReplacement
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra
open HigherToposTheory
open HigherToposTheory.EnrichedModel
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.Examples.CompatibleInjectiveReplacement

universe u

noncomputable section

local instance : ModelCategory (Type 0) := trivialModelStructure _
local instance : ModelCategory (Type 1) := trivialModelStructure _

private abbrev inclusion : Bool ⟶ Option Bool := ↾some

private abbrev moving : Fin 2 ⥤ Type 0 := ComposableArrows.mk₁ inclusion

private abbrev liftTypes : Type 0 ⥤ Type 1 := uliftFunctor.{1, 0}

private theorem injectiveFibrations_types :
    letI := trivialModelStructure (Type u)
    injectiveFibrations (Fin 2) (Type u) = ⊤ := by
  let := trivialModelStructure (Type u)
  ext X Y p
  constructor
  · exact fun _ ↦ trivial
  · intro _ X₀ Y₀ i hi
    let : ∀ j, IsIso (i.app j) := fun j ↦
      (trivialModelStructure_weakEquivalence_iff _ _).1
        ((diagramWeakEquivalences_iff i).1 hi.2 j)
    let := NatIso.isIso_of_isIso_app i
    infer_instance

/-- The enlarged diagram has the lifted inclusion of booleans into an option
type as its nonidentity structure map. Its strict limit needs only the
identity comparison into an injectively fibrant diagram. -/
example :
    (moving ⋙ liftTypes).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) (ULift.up true) =
      ULift.up (some true) ∧
    IsHomotopyLimit (limit.cone (moving ⋙ liftTypes)) := by
  refine ⟨rfl, ?_⟩
  apply (isHomotopyLimit_limitCone_iff_exists_replacement _).2
  let G := ofHoms (fun _ : Unit ↦ 𝟙 (moving ⋙ liftTypes))
  have hTest : G.rlp ≤ injectiveFibrations (Fin 2) (Type 1) := by
    rw [injectiveFibrations_types]
    exact le_top
  have hReflect : (trivialCofibrations (Type 1)).inverseImage liftTypes ≤
      trivialCofibrations (Type 0) := by
    intro X Y f hf
    have : IsIso (liftTypes.map f) := hf.2
    exact ⟨trivial, isIso_of_reflects_iso f liftTypes⟩
  have hTriv : G ≤ (trivialCofibrations (Type 1)).functorCategory (Fin 2) := by
    rintro X Y i ⟨⟨⟩⟩ j
    exact ⟨trivial, inferInstanceAs (IsIso (𝟙 _))⟩
  have hLift := diagramGenerators_le_map_of_pointwise_essImage liftTypes
    fullyFaithfulULiftFunctor G hReflect hTriv (by
      rintro ⟨⟨X, Y, i⟩, hi⟩ j
      change G i at hi
      cases hi
      exact ⟨liftTypes.obj_mem_essImage _, liftTypes.obj_mem_essImage _⟩)
  have hP : IsInjectivelyFibrant moving := by
    unfold IsInjectivelyFibrant
    rw [injectiveFibrations_types]
    trivial
  have h := isInjectivelyFibrant_whiskerRight_of_sharedGenerators liftTypes
    fullyFaithfulULiftFunctor G hTest hLift hP
  refine ⟨⟨_, 𝟙 _, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), h⟩, ?_⟩
  change WeakEquivalence (limMap (𝟙 (moving ⋙ liftTypes)))
  infer_instance

attribute [local instance] enrichedCategory

/-- The preimage of the lifted functor selecting the target of a walking
isomorphism selects that same target in the original enrichment. -/
example :
    let F := SSet.uliftFunctor.{1, 0}
    let ff := fullyFaithful_changeBaseLift.{0, 1} F fullyFaithfulSSetULift
    let f := selectObject SSet.{0} (C := walkingIsomorphism SSet.{0})
      WalkingIsomorphismObject.target
    (ff.preimage ((changeBaseLift.{0, 1} F).map f)).obj PUnit.unit =
      WalkingIsomorphismObject.target := by
  dsimp only
  rw [Functor.FullyFaithful.preimage_map]
  rfl

end

end HigherToposTheory.Examples.CompatibleInjectiveReplacement
