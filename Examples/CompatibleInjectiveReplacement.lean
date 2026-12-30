module

import HigherToposTheory.Chapter1.TrivialModelStructure
import HigherToposTheory.Chapter3.EnrichedModel.BoundedInjectiveReplacement
import LeanFormalizations.Quasicategories.FilteredUniverse
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Presentable.Type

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

/-- Actual bounded injective tests detect the map from the lifted Boolean
inclusion diagram to the terminal diagram. -/
example :
    ∃ H : MorphismProperty (Fin 2 ⥤ Type 1),
      H.rlp = injectiveFibrations (Fin 2) (Type 1) ∧
        H.rlp ((Functor.isTerminalConst (Fin 2) terminalIsTerminal).from (moving ⋙ liftTypes)) := by
  let G := ofHoms (fun _ : Unit ↦ 𝟙 (PUnit.{2} : Type 1))
  let : IsSmall.{1} G := isSmall_ofHoms _
  have hGrlp : G.rlp = fibrations (Type 1) := by
    ext X Y p
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rintro _ _ _ ⟨⟨⟩⟩
    infer_instance
  have hG : trivialCofibrations (Type 1) = weakSaturation.{1} G := by
    rw [weakSaturation_eq_llp_rlp_of_isLocallyPresentable, hGrlp, fibrations_llp]
  have : Fact (Cardinal.lift.{1} Cardinal.aleph0.{0}).IsRegular :=
    ⟨Cardinal.isRegular_lift_iff.mpr Cardinal.fact_isRegular_aleph0.out⟩
  have hPoint : IsCardinalPresentable (PUnit.{2} : Type 1) (Cardinal.lift.{1} Cardinal.aleph0.{0}) :=
    (hasCardinalLT_of_finite PUnit.{2} _ (by simp)).isCardinalPresentable
  obtain ⟨_, _, _, _, H, _, hH, _, _⟩ :=
    exists_injectiveFibrationGenerators_at_lifted_rank (K := Fin 2) Cardinal.aleph0.{0} G hG
      (by
        rintro ⟨⟨X, Y, f⟩, hf⟩
        change G f at hf
        obtain ⟨⟨⟩⟩ := hf
        exact ⟨hPoint, hPoint⟩)
  exact ⟨H, hH, by rw [hH, injectiveFibrations_types]; trivial⟩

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

/-- The singleton generator descends across the universe lift, so a finite
option type in the enlarged universe has an original-universe representative. -/
example : liftTypes.essImage (Option (ULift.{1} Bool)) := by
  let κ := Cardinal.lift.{1} Cardinal.aleph0.{0}
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_lift_iff.mpr
    Cardinal.fact_isRegular_aleph0.out⟩
  have hκ : Cardinal.aleph0.{1} ≤ κ := Cardinal.IsRegular.aleph0_le (Fact.out : κ.IsRegular)
  let P := ObjectProperty.singleton (PUnit.{2} : Type 1)
  have hPoint : IsCardinalPresentable (PUnit.{2} : Type 1) κ :=
    (hasCardinalLT_of_finite PUnit.{2} κ hκ).isCardinalPresentable
  have hPresentable : P ≤ isCardinalPresentable (Type 1) κ :=
    ObjectProperty.singleton_le_iff.2 hPoint
  have hLiftPoint : liftTypes.essImage (PUnit.{2} : Type 1) := by
    refine ⟨PUnit.{1}, ⟨Equiv.toIso ?_⟩⟩
    change ULift.{1} PUnit.{1} ≃ PUnit.{2}
    exact ⟨fun _ ↦ PUnit.unit, fun _ ↦ ULift.up PUnit.unit,
      fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  have hImage : P ≤ liftTypes.essImage := ObjectProperty.singleton_le_iff.2 hLiftPoint
  have hCore := isCardinalPresentable_le_essImage_of_strongGenerator liftTypes
    fullyFaithfulULiftFunctor Cardinal.aleph0.{0} P Types.isStrongGenerator_punit hPresentable hImage
  exact hCore _ (hasCardinalLT_of_finite (Option (ULift.{1} Bool)) κ hκ).isCardinalPresentable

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
