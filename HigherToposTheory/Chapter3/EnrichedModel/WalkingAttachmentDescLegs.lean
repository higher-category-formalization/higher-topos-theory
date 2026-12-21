module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentDesc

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
set_option maxHeartbeats 1000000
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

theorem attachmentOld_desc : attachmentOld i p ≫ attachmentDesc i p comm = f := by
  refine EnrichedFunctor.ext V (F := attachmentOld i p ≫ attachmentDesc i p comm)
    (G := f) (fun _ => rfl) ?_
  intro x y
  change (oldHom i (attaching p) x y ≫
      (liftRow (toOver f) (targetGenerator i p comm) (targetGenerator_restrict i p comm) x).app y) ≫
    𝟙 _ = f.map x y
  rw [Category.comp_id, oldHom_liftRow]

theorem attachmentNew_desc : attachmentNew i p ≫ attachmentDesc i p comm = g := by
  apply WalkingArrow.ext T (attachmentEndpoint i p comm Obj.source).symm (attachmentEndpoint i p comm Obj.target).symm
  change (generator i (attaching p) ≫ (liftRow (toOver f) (targetGenerator i p comm)
      (targetGenerator_restrict i p comm) (src p)).app (tgt p)) ≫ _ = _
  rw [generator_liftRow, targetGenerator, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
