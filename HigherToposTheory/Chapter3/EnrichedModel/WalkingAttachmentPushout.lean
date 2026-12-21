module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentUnique

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedReflexiveCoequalizers
open HigherToposTheory.EnrichedModel.WalkingArrow (Obj)

namespace HigherToposTheory.EnrichedModel.WalkingRightModule

universe w u

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)]

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
attribute [local instance] enrichedCategory

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorRight K) :=
  preservesSmallestColimits_of_preservesColimits (tensorRight K)

local instance (K : V) : PreservesColimitsOfSize.{0,0} (tensorLeft K) :=
  preservesSmallestColimits_of_preservesColimits (tensorLeft K)

noncomputable section

variable {S T : V} {C D : EnrichedCat.{w,u,w} V}
    (i : S ⟶ T) (p : walkingArrow S ⟶ C)

variable {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (comm : walkingArrowMap i ≫ g = p ≫ f)

/-- The sequential hom filtration computes the actual walking-arrow pushout
with the old and characteristic legs specified above. -/
theorem attachment_isPushout :
    IsPushout (walkingArrowMap i) p (attachmentNew i p) (attachmentOld i p) := by
  refine ⟨⟨attachment_comm i p⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => attachmentDesc i p s.condition)
    (fun s => attachmentNew_desc i p s.condition)
    (fun s => attachmentOld_desc i p s.condition)
    (fun s m hl hr => attachmentDesc_unique i p s.condition m hl hr)⟩⟩

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
