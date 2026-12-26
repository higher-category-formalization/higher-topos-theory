module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.CompatibleInjectiveReplacement
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open HigherToposTheory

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
    ∃ T : InjectiveFibrantReplacement (moving ⋙ liftTypes),
      WeakEquivalence (limMap T.hom) := by
  refine ⟨rfl, ?_⟩
  let G := (injectiveCofibrations (Fin 2) (Type 0) ⊓
    diagramWeakEquivalences (Fin 2) (Type 0)).map
    ((Functor.whiskeringRight (Fin 2) _ _).obj liftTypes)
  have hTest : G.rlp ≤ injectiveFibrations (Fin 2) (Type 1) := by
    rw [injectiveFibrations_types]
    exact le_top
  have hP : IsInjectivelyFibrant moving := by
    unfold IsInjectivelyFibrant
    rw [injectiveFibrations_types]
    trivial
  have h := isInjectivelyFibrant_whiskerRight_of_sharedGenerators liftTypes
    fullyFaithfulULiftFunctor G hTest le_rfl hP
  refine ⟨⟨_, 𝟙 _, (diagramWeakEquivalences_iff _).2 (fun _ ↦ inferInstance), h⟩, ?_⟩
  change WeakEquivalence (limMap (𝟙 (moving ⋙ liftTypes)))
  infer_instance

end

end HigherToposTheory.Examples.CompatibleInjectiveReplacement
