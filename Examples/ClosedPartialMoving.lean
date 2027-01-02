module

import HigherToposTheory.Chapter1.ClosedPartial
import Mathlib.Topology.Order

open Set HigherToposTheory.ClosedPartial

namespace HigherToposTheory.Examples.ClosedPartialMoving
noncomputable section

private inductive Point
  | left | middle | right
  deriving DecidableEq

private inductive Bit
  | off | on
  deriving DecidableEq

local instance : TopologicalSpace Point := ⊥
local instance : DiscreteTopology Point := ⟨rfl⟩
local instance : TopologicalSpace Bit := ⊥
local instance : DiscreteTopology Bit := ⟨rfl⟩

private def region : Set Point := {x | x = Point.left ∨ x = Point.middle}
private theorem regionClosed : IsClosed region := isClosed_discrete _
private theorem left_mem : Point.left ∈ region := Or.inl rfl
private theorem middle_mem : Point.middle ∈ region := Or.inr rfl
private theorem right_notMem : Point.right ∉ region := by
  simp [region]

private def totalPayload : C(Point, Bit) :=
  ⟨fun x => match x with
    | .left => .off
    | .middle => .on
    | .right => .off, continuous_of_discreteTopology⟩

private def payload : C(region, Bit) :=
  ⟨fun x => totalPayload x.val, totalPayload.continuous.comp continuous_subtype_val⟩

private def flip : C(Bit, Bit) :=
  ⟨fun x => match x with
    | .off => .on
    | .on => .off, continuous_of_discreteTopology⟩

private def extended : C(Point, PartialClassifier Bit) := extension regionClosed payload
private def posted : C(Point, PartialClassifier Bit) := (mapPart flip).comp extended

-- The exact domain survives extension and nonconstant postcomposition.
private theorem posted_domain : domain posted = region :=
  (domain_postcomp flip extended).trans (domain_extension regionClosed payload)

-- Two distinct payloads move, while the absent point remains outside.
private theorem posted_left : posted Point.left = incl Bit.on := by
  calc
    posted Point.left = mapFun flip (incl (payload ⟨Point.left, left_mem⟩)) :=
      congrArg (mapFun flip) (extend_mem payload left_mem)
    _ = incl Bit.on := rfl

private theorem posted_middle : posted Point.middle = incl Bit.off := by
  calc
    posted Point.middle = mapFun flip (incl (payload ⟨Point.middle, middle_mem⟩)) :=
      congrArg (mapFun flip) (extend_mem payload middle_mem)
    _ = incl Bit.off := rfl

private theorem posted_right : posted Point.right = outside :=
  (congrArg (mapFun flip) (extend_notMem payload right_notMem)).trans (mapFun_outside flip)

-- Use the actual chosen continuous restriction, not a replacement point map.
private def leftInPosted : domain posted := ⟨Point.left, posted_domain.symm ▸ left_mem⟩
private def middleInPosted : domain posted := ⟨Point.middle, posted_domain.symm ▸ middle_mem⟩

example : restriction posted leftInPosted = Bit.on := by
  apply incl_injective
  exact (incl_restrictFun posted leftInPosted).trans posted_left

example : restriction posted middleInPosted = Bit.off := by
  apply incl_injective
  exact (incl_restrictFun posted middleInPosted).trans posted_middle

example : Point.right ∉ domain posted := posted_domain.symm ▸ right_notMem

example : posted Point.right = outside := posted_right

-- A concrete actual Option functor law on a moved payload.
example : mapFun (flip.comp flip) (incl Bit.off) =
    mapFun (ContinuousMap.id Bit) (incl Bit.off) := by
  calc
    mapFun (flip.comp flip) (incl Bit.off) = mapFun flip (mapFun flip (incl Bit.off)) :=
      mapFun_comp flip flip _
    _ = incl Bit.off := rfl
    _ = mapFun (ContinuousMap.id Bit) (incl Bit.off) := (mapFun_id _).symm


end
end HigherToposTheory.Examples.ClosedPartialMoving
