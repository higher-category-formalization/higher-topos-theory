module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.CategoryTheory.Equivalence

/-!
# The homotopy category after enlarging the universe

Lifting all simplices of a simplicial set to a larger universe does not change its homotopy
category, up to an equivalence which is the evident bijection on objects.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe w u

namespace HigherToposTheory

noncomputable section

variable (X : SSet.{u})

/-- The edge of `X` underlying an edge of its universe lift. -/
@[expose] def edgeULiftDown {X : SSet.{u}} {x y : ((SSet.uliftFunctor.{w, u}).obj X) _⦋0⦌}
    (e : Edge x y) : Edge x.down y.down :=
  Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq)

/-- The universe lift of an edge. -/
@[expose] def edgeULiftUp {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) :
    Edge (X := (SSet.uliftFunctor.{w, u}).obj X) (ULift.up x) (ULift.up y) :=
  Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)

/-- The triangle of `X` underlying a triangle of its universe lift. -/
@[expose] def compStructULiftDown {X : SSet.{u}} {x y z : ((SSet.uliftFunctor.{w, u}).obj X) _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : Edge.CompStruct e f g) :
    Edge.CompStruct (edgeULiftDown e) (edgeULiftDown f) (edgeULiftDown g) :=
  Edge.CompStruct.mk h.simplex.down (congrArg ULift.down h.d₂) (congrArg ULift.down h.d₀)
    (congrArg ULift.down h.d₁)

/-- The universe lift of a triangle. -/
@[expose] def compStructULiftUp {X : SSet.{u}} {x y z : X _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : Edge.CompStruct e f g) :
    Edge.CompStruct (edgeULiftUp.{w} e) (edgeULiftUp f) (edgeULiftUp g) :=
  Edge.CompStruct.mk (ULift.up h.simplex) (congrArg ULift.up h.d₂) (congrArg ULift.up h.d₀)
    (congrArg ULift.up h.d₁)

/-- The comparison from the homotopy category of the universe lift to the original one. -/
@[expose] def homotopyCategoryULiftDown :
    ((SSet.uliftFunctor.{w, u}).obj X).HomotopyCategory ⥤ X.HomotopyCategory :=
  Truncated.HomotopyCategory.lift (fun x ↦ HomotopyCategory.mk (ULift.down x))
    (fun e ↦ HomotopyCategory.homMk (edgeULiftDown (Edge.ofTruncated e)))
    (fun x ↦ HomotopyCategory.homMk_id (X := X) (ULift.down x))
    (fun {_ _ _ e₀₁ e₁₂ e₀₂} h ↦ HomotopyCategory.homMk_comp_homMk (compStructULiftDown
      (e := Edge.ofTruncated e₀₁) (f := Edge.ofTruncated e₁₂) (g := Edge.ofTruncated e₀₂)
      (Edge.CompStruct.ofTruncated h)))

@[simp]
theorem homotopyCategoryULiftDown_obj (x : ((SSet.uliftFunctor.{w, u}).obj X) _⦋0⦌) :
    (homotopyCategoryULiftDown X).obj (HomotopyCategory.mk x) = HomotopyCategory.mk x.down :=
  rfl

@[simp]
theorem homotopyCategoryULiftDown_map {x y : ((SSet.uliftFunctor.{w, u}).obj X) _⦋0⦌}
    (e : Edge x y) : (homotopyCategoryULiftDown X).map (HomotopyCategory.homMk e) =
      HomotopyCategory.homMk (edgeULiftDown e) :=
  Category.id_comp _

/-- The comparison from the homotopy category to that of the universe lift. -/
@[expose] def homotopyCategoryULiftUp :
    X.HomotopyCategory ⥤ ((SSet.uliftFunctor.{w, u}).obj X).HomotopyCategory :=
  Truncated.HomotopyCategory.lift
    (fun x ↦ HomotopyCategory.mk (X := (SSet.uliftFunctor.{w, u}).obj X) (ULift.up x))
    (fun e ↦ HomotopyCategory.homMk (edgeULiftUp (Edge.ofTruncated e)))
    (fun x ↦ HomotopyCategory.homMk_id (X := (SSet.uliftFunctor.{w, u}).obj X) (ULift.up x))
    (fun {_ _ _ e₀₁ e₁₂ e₀₂} h ↦ HomotopyCategory.homMk_comp_homMk (compStructULiftUp
      (e := Edge.ofTruncated e₀₁) (f := Edge.ofTruncated e₁₂) (g := Edge.ofTruncated e₀₂)
      (Edge.CompStruct.ofTruncated h)))

@[simp]
theorem homotopyCategoryULiftUp_map {x y : X _⦋0⦌} (e : Edge x y) :
    (homotopyCategoryULiftUp.{w} X).map (HomotopyCategory.homMk e) =
      HomotopyCategory.homMk (edgeULiftUp e) :=
  Category.id_comp _

/-- Enlarging the universe does not change the homotopy category. -/
@[expose] def homotopyCategoryULiftEquivalence :
    ((SSet.uliftFunctor.{w, u}).obj X).HomotopyCategory ≌ X.HomotopyCategory :=
  CategoryTheory.Equivalence.mk (homotopyCategoryULiftDown X) (homotopyCategoryULiftUp X)
    (Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun _ _ e ↦
      (Category.comp_id _).trans (Eq.trans
        ((congrArg (homotopyCategoryULiftUp X).map
          (homotopyCategoryULiftDown_map X (Edge.ofTruncated e))).trans
            (homotopyCategoryULiftUp_map X (edgeULiftDown (Edge.ofTruncated e)))).symm
        (Category.id_comp _).symm))
    (Truncated.HomotopyCategory.mkNatIso (fun _ ↦ Iso.refl _) fun _ _ e ↦
      (Category.comp_id _).trans (Eq.trans
        ((congrArg (homotopyCategoryULiftDown X).map
          (homotopyCategoryULiftUp_map X (Edge.ofTruncated e))).trans
            (homotopyCategoryULiftDown_map X (edgeULiftUp (Edge.ofTruncated e))))
        (Category.id_comp _).symm))

instance : (homotopyCategoryULiftDown.{w} X).IsEquivalence :=
  (homotopyCategoryULiftEquivalence X).isEquivalence_functor

end

end HigherToposTheory
