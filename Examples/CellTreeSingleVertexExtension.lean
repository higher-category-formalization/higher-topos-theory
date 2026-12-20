module

import HigherToposTheory.Chapter1.CellTreeSingleVertexExtension
import Mathlib.CategoryTheory.Limits.Preorder

/-!
Adjoin a cell to the left branch of a tree of subsets under `{0}`. Attaching the same cell
over both branches gives a strictly larger vertex and a pushout of the actual latching map.
-/

open CategoryTheory Limits HigherToposTheory CellTree CellTree.ExtensionVertex

namespace CellTreeSingleVertexExtensionExample

private inductive Branch
  | left
  | right

private instance : PartialOrder Branch where
  le := Eq
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private instance : WellFoundedLT Branch :=
  ⟨fun a ↦ ⟨a, fun b h ↦ (not_lt_of_ge (show a ≤ b from Eq.symm h.le) h).elim⟩⟩

local instance : HasColimitsOfSize.{0,0} (Set ℕ) where
  has_colimits_of_shape _ := {
    has_colimit F := (Preorder.hasColimit_iff_hasLUB F).2
      ⟨sSup (Set.range F.obj), isLUB_sSup _⟩
  }

private abbrev root : Set ℕ := {0}

private def label : Branch → ℕ
  | .left => 1
  | .right => 2

private def branchObj (a : Branch) : Under root :=
  Under.mk (homOfLE (Set.subset_insert (label a) root))

private def branches : Branch ⥤ Under root where
  obj := branchObj
  map h := eqToHom (congrArg branchObj (leOfHom h))
  map_id _ := by simp
  map_comp _ _ := by
    apply Under.UnderMorphism.ext
    exact Subsingleton.elim _ _

private noncomputable def tree : CellTree (⊤ : MorphismProperty (Set ℕ)) root Branch where
  diagram := branches
  cellSource a := (colimit (CellTree.restrict branches (Set.Iio a))).right
  cellTarget a := (branches.obj a).right
  cell a := (latchingMap branches a).right
  cell_mem _ := trivial
  attach _ := 𝟙 _
  cellMap _ := 𝟙 _
  isPushout _ := IsPushout.of_vert_isIso ⟨by simp⟩

private def support : LowerSet Branch :=
  ⟨{Branch.left}, fun _ _ h hb ↦ (show _ = _ from h).symm ▸ hb⟩

private def allBranches : LowerSet Branch :=
  ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩

private def leftInSupport : support.carrier := ⟨.left, rfl⟩

private def leftInBoth : allBranches.carrier := ⟨leftInSupport, trivial⟩

private def generator : ({1} : Set ℕ) ⟶ ({1, 3} : Set ℕ) :=
  homOfLE (by simp)

private noncomputable def attach : ({1} : Set ℕ) ⟶
    (colimit (CellTree.restrict tree.diagram support.carrier)).right :=
  homOfLE (by simp [tree, branches, branchObj, label, leftInSupport]) ≫
    (colimit.ι (CellTree.restrict tree.diagram support.carrier) leftInSupport).right

private theorem support_subset : support.carrier ⊆ allBranches.carrier := Set.subset_univ _

private noncomputable def includeSupport :
    colimit (CellTree.restrict tree.diagram support.carrier) ⟶
      colimit (CellTree.restrict tree.diagram allBranches.carrier) :=
  inclusion tree.diagram support_subset

private noncomputable def attachToBoth := attach ≫ includeSupport.right

private noncomputable def refined := tree.extendVertex support generator trivial attach

private noncomputable def original := tree.extendVertex allBranches generator trivial attachToBoth

private noncomputable def compareSupport :
    colimit (CellTree.restrict tree.diagram support.carrier) ⟶
      colimit (CellTree.restrict original.diagram (Set.Iio .new)) :=
  includeSupport ≫ (extensionSupportIso allBranches tree.diagram (f := generator) attachToBoth).hom

private theorem factor :
    attach ≫ compareSupport.right = original.attach .new :=
  (Category.assoc attach includeSupport.right
    (extensionSupportIso allBranches tree.diagram (f := generator) attachToBoth).hom.right).symm

private noncomputable def comparison :
    refined.diagram.obj .new ⟶ original.diagram.obj .new :=
  tree.extensionComparison support original .new attach compareSupport factor

private noncomputable def latchComparison :
    colimit (CellTree.restrict refined.diagram (Set.Iio .new)) ⟶
      colimit (CellTree.restrict original.diagram (Set.Iio .new)) :=
  (extensionSupportIso support tree.diagram (f := generator) attach).inv ≫ compareSupport

/-- The retained right branch is incomparable with the new vertex. -/
example :
    ¬ (old .right : ExtensionVertex support) ≤ .new ∧
      ¬ (new : ExtensionVertex support) ≤ old .right := by
  refine ⟨?_, not_new_le_old (K := support) Branch.right⟩
  intro h
  have h' : Branch.right = .left := Set.mem_singleton_iff.mp (old_le_new.mp h)
  exact Branch.noConfusion h'

example : refined.diagram.obj (old .right) = tree.diagram.obj .right := rfl

example : refined.cell (old .right) = tree.cell .right := rfl

example : (refined.diagram.obj .new).hom =
    (colimit (CellTree.restrict tree.diagram support.carrier)).hom ≫
      pushout.inr generator attach := rfl

example {a b : Branch} (h : a ≤ b) :
    refined.diagram.map (homOfLE (old_le_old.mpr h) : old a ⟶ old b) =
      tree.diagram.map (homOfLE h) := rfl

/-- The actual latching leg out of the left branch is its inclusion into the pushout. -/
example :
    colimit.ι (CellTree.restrict refined.diagram (Set.Iio .new))
        (newPredecessors support leftInSupport) ≫ latchingMap refined.diagram .new =
      colimit.ι (CellTree.restrict tree.diagram support.carrier) leftInSupport ≫
        Under.homMk (pushout.inr generator attach) :=
  (ι_latchingMap refined.diagram .new (newPredecessors support leftInSupport)).trans rfl

example :
    IsPushout (latchingMap refined.diagram .new) latchComparison comparison
      (latchingMap original.diagram .new) :=
  tree.isPushout_extensionComparison support original .new attach compareSupport factor

/-- The comparison of latching objects sends the left leg to the original left leg. -/
example :
    colimit.ι (CellTree.restrict refined.diagram (Set.Iio .new))
        (newPredecessors support leftInSupport) ≫ latchComparison =
      colimit.ι (CellTree.restrict original.diagram (Set.Iio .new))
        (newPredecessors allBranches leftInBoth) := by
  refine (ι_extensionSupportIso_hom_assoc support tree.diagram attach leftInSupport
    latchComparison).symm.trans ?_
  refine Eq.trans ?_ (ι_extensionSupportIso_hom allBranches tree.diagram attachToBoth leftInBoth)
  change colimit.ι (CellTree.restrict tree.diagram support.carrier) leftInSupport ≫
      (extensionSupportIso support tree.diagram (f := generator) attach).hom ≫
        ((extensionSupportIso support tree.diagram (f := generator) attach).inv ≫
          includeSupport ≫ (extensionSupportIso allBranches tree.diagram (f := generator)
            attachToBoth).hom) = _
  simp only [Iso.hom_inv_id_assoc, includeSupport, ι_inclusion_assoc, leftInBoth]

/-- The vertex comparison agrees on the generator target. -/
example : pushout.inl generator attach ≫ comparison.right = pushout.inl generator attachToBoth :=
  tree.cellMap_extensionComparison_right support original .new attach compareSupport factor

/-- The right branch contributes the point 2 to the original pushout only. -/
example : ¬ IsIso comparison := by
  intro h
  let leftCocone : Cocone (CellTree.restrict tree.diagram support.carrier) := {
    pt := branchObj .left
    ι.app b := eqToHom (congrArg branchObj (Set.mem_singleton_iff.mp b.property))
    ι.naturality := by
      intro a b g
      apply Under.UnderMorphism.ext
      exact Subsingleton.elim _ _
  }
  have leftBound : (branchObj .left).right ⟶ ({0, 1, 3} : Set ℕ) :=
    homOfLE (by simp [branchObj, label, root, Set.insert_subset_iff])
  let bound : (refined.diagram.obj .new).right ⟶ ({0, 1, 3} : Set ℕ) :=
    pushout.desc (homOfLE (by simp))
      ((colimit.desc _ leftCocone).right ≫ leftBound) (Subsingleton.elim _ _)
  let fromRight : (branchObj .right).right ⟶ (original.diagram.obj .new).right :=
    (colimit.ι (CellTree.restrict tree.diagram allBranches.carrier) ⟨.right, trivial⟩).right ≫
      pushout.inr generator attachToBoth
  have impossible := leOfHom (fromRight ≫ (inv comparison).right ≫ bound)
    (show 2 ∈ (branchObj .right).right by simp [branchObj, label])
  simp at impossible

end CellTreeSingleVertexExtensionExample
