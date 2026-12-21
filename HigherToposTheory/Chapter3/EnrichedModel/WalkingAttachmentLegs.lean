module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingWordUniversal
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators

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

variable {S T : V} {C : EnrichedCat.{w,u,w} V}
    (i : S ⟶ T) (p : walkingArrow S ⟶ C)

abbrev src := p.obj Obj.source
abbrev tgt := p.obj Obj.target
abbrev attaching := p.map Obj.source Obj.target

def attachment : EnrichedCat.{w,u,w} V :=
  @EnrichedCat.of V _ _ C (enrichment i (attaching p))

/-- The old functor is the identity on objects and the zero-stage leg on homs. -/
def attachmentOld : C ⟶ attachment i p where
  obj := id
  map := oldHom i (attaching p)
  map_id _ := rfl
  map_comp x y z := (oldHom_comp i (attaching p) x y z).symm

/-- The characteristic walking arrow uses the actual generator of the colimit. -/
def attachmentNew : walkingArrow T ⟶ attachment i p :=
  @WalkingArrow.desc V _ _ _ _ _ C (enrichment i (attaching p))
    T (src p) (tgt p) (generator i (attaching p))

theorem attachment_comm : walkingArrowMap i ≫ attachmentNew i p = p ≫ attachmentOld i p := by
  refine WalkingArrow.ext S (F := walkingArrowMap i ≫ attachmentNew i p)
    (G := p ≫ attachmentOld i p) rfl rfl ?_
  change (i ≫ generator i (attaching p)) ≫ 𝟙 _ =
    attaching p ≫ oldHom i (attaching p) (src p) (tgt p)
  rw [Category.comp_id, generator_restrict]

variable {D : EnrichedCat.{w,u,w} V}

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
