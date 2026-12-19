module

import HigherToposTheory.Chapter1.CellTreeSaturation
import Mathlib.CategoryTheory.Limits.Preorder

/-! A two-branch tree of subsets of Bool under the empty set. -/

open CategoryTheory Limits MorphismProperty HigherToposTheory

namespace CellTreeExample

inductive Vertex where
  | left
  | right

instance : PartialOrder Vertex where
  le := Eq
  le_refl := fun _ ↦ rfl
  le_trans := fun _ _ _ h h' ↦ h.trans h'
  le_antisymm := fun _ _ h _ ↦ h

instance : WellFoundedLT Vertex :=
  ⟨fun a ↦ ⟨a, fun b h ↦ (not_lt_of_ge (show a ≤ b from Eq.symm h.le) h).elim⟩⟩

local instance : HasColimitsOfSize.{0,0} (Set Bool) where
  has_colimits_of_shape _ := {
    has_colimit F := (Preorder.hasColimit_iff_hasLUB F).2
      ⟨sSup (Set.range F.obj), isLUB_sSup _⟩
  }

def color : Vertex → Bool
  | .left => false
  | .right => true

def object (a : Vertex) : Under (∅ : Set Bool) :=
  Under.mk (homOfLE (Set.empty_subset {color a}))

def diagram : Vertex ⥤ Under (∅ : Set Bool) where
  obj := object
  map {i j} f := eqToHom (congrArg object (leOfHom f : i = j))
  map_id _ := by simp
  map_comp _ _ := by
    apply Under.UnderMorphism.ext
    exact Subsingleton.elim _ _

noncomputable def generators : MorphismProperty (Set Bool) :=
  ofHoms (fun a ↦ (CellTree.latchingMap diagram a).right)

noncomputable def tree : CellTree generators ∅ Vertex where
  diagram := diagram
  cellSource a := (colimit (CellTree.restrict diagram (Set.Iio a))).right
  cellTarget a := (diagram.obj a).right
  cell a := (CellTree.latchingMap diagram a).right
  cell_mem a := ⟨a⟩
  attach _ := 𝟙 _
  cellMap _ := 𝟙 _
  isPushout _ := IsPushout.of_vert_isIso ⟨by simp⟩

def lower : Set Vertex := {Vertex.left}

theorem lower_isLowerSet : IsLowerSet lower := by
  intro i j hij hj
  exact (show j = i from hij).symm ▸ hj

/-- Adding the right branch is an actual map in the saturation of the two cell attachments. -/
example :
    weakSaturation.{0} generators
      (CellTree.inclusion tree.diagram (Set.subset_univ lower)).right :=
  tree.inclusion_mem_weakSaturation lower_isLowerSet (by simp [IsLowerSet]) _

/-- The singleton left restriction has no right color in its colimit. The canonical inclusion
to the whole tree therefore cannot be invertible. -/
example :
    ¬ IsIso (CellTree.inclusion tree.diagram (Set.subset_univ lower)).right := by
  intro hi
  let c : Cocone (CellTree.restrict tree.diagram lower) := {
    pt := object .left
    ι.app b := eqToHom (congrArg object (Set.mem_singleton_iff.mp b.property))
    ι.naturality := by
      intro a b f
      apply Under.UnderMorphism.ext
      exact Subsingleton.elim _ _
  }
  let f := (colimit.ι (CellTree.restrict tree.diagram Set.univ) ⟨Vertex.right, trivial⟩).right ≫
    inv ((CellTree.inclusion tree.diagram (Set.subset_univ lower)).right) ≫
    (colimit.desc _ c).right
  have hf : ({true} : Set Bool) ⊆ {false} := leOfHom f
  have hc := hf (show true ∈ ({true} : Set Bool) by simp)
  simp at hc

end CellTreeExample
