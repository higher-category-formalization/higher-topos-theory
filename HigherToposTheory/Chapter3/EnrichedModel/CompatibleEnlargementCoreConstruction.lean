module

public import HigherToposTheory.Chapter3.EnrichedModel.CompatibleEnlargementStability
public import HigherToposTheory.Chapter3.EnrichedModel.PresentableUniverseCore

/-!
# A shared small core for the ordinary presentable universe enlargement

The comparison into the enlarged continuous presheaves has the shared core
used in the compatible model construction. Its rank is the given original
presentability rank, and its generator consists of the original small model
of objects presentable at that rank.
-/

public section

open CategoryTheory Limits
open HigherToposTheory.EnrichedModel

namespace HigherToposTheory.PresentableUniverseCore

universe w v u

variable (C : Type u) [Category.{w} C] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable C κ]

/-- The ordinary universe enlargement has a shared small core at the chosen
original rank. -/
@[expose]
noncomputable def sharedSmallCore :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    SharedSmallCore.{w, max (w + 1) v} (toContinuousPresheaves.{w, max (w + 1) v} C κ) := by
  letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
  letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
  let F := toContinuousPresheaves.{w, max (w + 1) v} C κ
  let P := ObjectProperty.ofObj (inclusion C κ).obj
  refine { fullyFaithful := fullyFaithful_toContinuousPresheaves C κ
           preservesColimits := preservesColimitsOfSize_toContinuousPresheaves C κ
           rank := κ
           rank_regular := inferInstance
           generator := P
           generator_small := inferInstance
           generator_strong := isStrongGenerator_core C κ
           generator_presentable := ?_
           image_strong := ?_
           image_presentable := ?_ }
  · rintro _ ⟨A⟩
    exact ((equivSmallModel.{w} (isCardinalPresentable C κ).FullSubcategory).inverse.obj A).property
  · apply ObjectProperty.IsStrongGenerator.mk_of_exists_colimitsOfShape
    intro X
    obtain ⟨I, _, _, ⟨p⟩⟩ := exists_cardinalFilteredCoreImagePresentation C κ X
    refine ⟨I, inferInstance, ⟨p.ofLE ?_⟩⟩
    rintro _ ⟨A⟩
    exact ObjectProperty.prop_map_obj P F (ObjectProperty.ofObj_apply (inclusion C κ).obj A)
  · rintro _ ⟨_, ⟨A⟩, ⟨e⟩⟩
    refine @isCardinalPresentable_of_iso _ _ _ _ e _ _ ?_
    exact isCardinalPresentable_coreImage.{w, v} C κ A

/-- The shared rank is the chosen original presentability rank. -/
theorem sharedSmallCore_rank :
    letI : IsLocallyPresentable.{w} C := ⟨⟨κ, inferInstance, inferInstance⟩⟩
    letI : Fact (Cardinal.lift.{max (w + 1) v} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    letI := isCardinalLocallyPresentable_continuousPresheaves.{w, v} C κ
    (sharedSmallCore.{w, v} C κ).rank = κ := rfl

end HigherToposTheory.PresentableUniverseCore
