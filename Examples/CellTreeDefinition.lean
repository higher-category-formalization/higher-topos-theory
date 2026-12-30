module

import HigherToposTheory.Chapter1.CellTreeDefinition
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.SetTheory.Cardinal.Finite

/-! A tree with two incomparable vertices over a root with two points. One vertex adds a point,
the other identifies the two points. Its squares are given over the root, which is the colimit
of the empty family of strict predecessors. -/

open CategoryTheory Limits HigherToposTheory

namespace CellTreeDefinitionExample

/-- Two incomparable vertices. -/
private inductive Vertex | add | collapse

private instance : PartialOrder Vertex where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

private theorem isMin (a : Vertex) : IsMin a := fun _ h ↦ h.symm.le

private instance : WellFoundedLT Vertex :=
  wellFoundedLT_iff_exists_minimal.2 fun _ ⟨a, ha⟩ ↦ ⟨a, ha, fun _ _ _ ↦ isMin a ‹_›⟩

private def source : Vertex → Type
  | .add => PEmpty
  | .collapse => Bool

private def cell : ∀ a, source a ⟶ PUnit
  | .add => ↾PEmpty.elim
  | .collapse => ↾fun _ ↦ PUnit.unit

private def attach : ∀ a, source a ⟶ Bool
  | .add => ↾PEmpty.elim
  | .collapse => 𝟙 Bool

private def stage : Vertex → Under Bool
  | .add => Under.mk (↾Sum.inl : Bool ⟶ Bool ⊕ PUnit.{1})
  | .collapse => Under.mk (↾fun _ ↦ PUnit.unit : Bool ⟶ PUnit.{1})

private def point : ∀ a, (PUnit : Type) ⟶ (stage a).right
  | .add => ↾Sum.inr
  | .collapse => 𝟙 PUnit

private theorem square : ∀ a, IsPushout (cell a) (attach a) (point a) (stage a).hom
  | .add => by
    refine IsPushout.of_isColimit' ⟨by ext x; exact PEmpty.elim x⟩ ?_
    refine PushoutCocone.IsColimit.mk _ (fun s ↦ ↾Sum.elim s.inr s.inl) (fun _ ↦ rfl)
      (fun _ ↦ rfl) fun s m hl hr ↦ ?_
    ext x
    cases x with
    | inl b => exact ConcreteCategory.congr_hom hr b
    | inr p => exact ConcreteCategory.congr_hom hl p
  | .collapse => by
    have : IsIso (attach .collapse) := inferInstanceAs (IsIso (𝟙 Bool))
    have : IsIso (point .collapse) := inferInstanceAs (IsIso (𝟙 PUnit))
    exact IsPushout.of_vert_isIso ⟨rfl⟩

private def diagram : Vertex ⥤ Under Bool where
  obj := stage
  map f := eqToHom (congrArg stage (leOfHom f))

private instance (a : Vertex) : IsEmpty (Set.Iio a) := ⟨fun b ↦ (isMin a).not_lt b.property⟩

private def root (a : Vertex) : Cocone (earlierStages diagram a) where
  pt := Under.mk (𝟙 Bool)
  ι.app b := isEmptyElim b
  ι.naturality b := isEmptyElim b

private noncomputable def rootIsColimit (a : Vertex) : IsColimit (root a) where
  desc s := Under.mkIdInitial.to s.pt
  fac _ b := isEmptyElim b
  uniq _ _ _ := Under.mkIdInitial.hom_ext _ _

private abbrev cells : MorphismProperty (Type 0) := MorphismProperty.ofHoms cell

private noncomputable def tree : CellTree cells Bool Vertex :=
  .ofSquares diagram root rootIsColimit cell (fun a ↦ ⟨a⟩) attach point fun a ↦ by
    have h : ((rootIsColimit a).desc ((Set.principalSegIio a).cocone diagram)).right =
        (stage a).hom := by
      change _ = (diagram.obj a).hom
      simpa [root] using Under.w ((rootIsColimit a).desc ((Set.principalSegIio a).cocone diagram))
    exact h ▸ square a

/-- The index is not linearly ordered. The vertex `add` has three points and the vertex
`collapse` has one, so neither stage is obtained from the other. -/
example : ¬ (Vertex.add ≤ .collapse ∨ Vertex.collapse ≤ .add) ∧
    Nat.card (tree.diagram.obj .add).right = 3 ∧
    Nat.card (tree.diagram.obj .collapse).right = 1 := by
  refine ⟨fun h ↦ h.elim (fun h ↦ (nomatch h)) (fun h ↦ (nomatch h)), ?_, ?_⟩
  · change Nat.card (Bool ⊕ PUnit.{1}) = 3
    simp
  · change Nat.card PUnit.{1} = 1
    simp

/-- Both cells are attached to the root, although the initial object of sets is empty: a map
from the source `Bool` of the second cell to an empty set does not exist. -/
example : (∀ a, ∃ b : tree.cellSource a ⟶ Bool,
    IsPushout (tree.cell a) b (tree.cellMap a) (tree.diagram.obj a).hom) ∧
      IsEmpty (tree.cellSource .collapse ⟶ (PEmpty : Type)) :=
  ⟨fun a ↦ tree.exists_isPushout_of_isMin (isMin a), ⟨fun f ↦ (f true).elim⟩⟩

end CellTreeDefinitionExample
