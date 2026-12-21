module

public import HigherToposTheory.Chapter3.EnrichedModel.WalkingAttachmentLegs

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

omit [HasColimitsOfSize.{w,w} V] [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorLeft K)]
  [∀ K : V, PreservesColimitsOfSize.{w,w} (tensorRight K)] in
theorem enrichedFunctor_map_eq {A B : EnrichedCat.{w,u,w} V} {f g : A ⟶ B} (e : f = g) (x y : A) :
    f.map x y ≫ eqToHom (congrArg₂ (fun x y : B => x ⟶[V] y)
      (congrArg (fun f : A ⟶ B => f.obj x) e) (congrArg (fun f : A ⟶ B => f.obj y) e)) =
      g.map x y := by
  subst g
  exact Category.comp_id _

abbrev toOver (f : C ⟶ D) : Over (inferInstance : EnrichedCategory V C)
    (inferInstance : EnrichedCategory V D) f.obj :=
  ⟨f.map, f.map_id, f.map_comp⟩

variable {f : C ⟶ D} {g : walkingArrow T ⟶ D}
    (comm : walkingArrowMap i ≫ g = p ≫ f)

include comm in
theorem attachmentEndpoint (z : walkingArrow S) :
    g.obj (match z with | Obj.source => Obj.source | Obj.target => Obj.target) = f.obj (p.obj z) := by
  cases z
  · exact congrArg (fun F : walkingArrow S ⟶ D => F.obj Obj.source) comm
  · exact congrArg (fun F : walkingArrow S ⟶ D => F.obj Obj.target) comm

/-- Transport the specified generator along the endpoint equalities of the supplied cocone. -/
def targetGenerator : T ⟶ f.obj (src p) ⟶[V] f.obj (tgt p) :=
  g.map Obj.source Obj.target ≫ eqToHom (by rw [attachmentEndpoint i p comm Obj.source,
    attachmentEndpoint i p comm Obj.target])

theorem targetGenerator_restrict : i ≫ targetGenerator i p comm = attaching p ≫ f.map (src p) (tgt p) := by
  rw [targetGenerator, ← Category.assoc]
  exact enrichedFunctor_map_eq comm Obj.source Obj.target

/-- Descend an arbitrary cocone with its original object function. -/
def attachmentDesc : attachment i p ⟶ D where
  obj := f.obj
  map := (desc (toOver f) (targetGenerator i p comm) (targetGenerator_restrict i p comm)).map
  map_id := (desc (toOver f) (targetGenerator i p comm) (targetGenerator_restrict i p comm)).id
  map_comp := (desc (toOver f) (targetGenerator i p comm) (targetGenerator_restrict i p comm)).comp

end

end HigherToposTheory.EnrichedModel.WalkingRightModule
