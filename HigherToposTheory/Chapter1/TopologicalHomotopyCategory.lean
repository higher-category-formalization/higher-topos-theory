module

public import HigherToposTheory.Chapter1.TopologicalCategories
public import Mathlib.Topology.Connected.PathConnected
import all HigherToposTheory.Chapter1.TopologicalCategories
import all HigherToposTheory.Chapter1.CompactlyGeneratedProducts

/-!
# The path-component category of a topological category

HTT Definition 1.1.3.2. To descend composition we pair the paths as CG
morphisms out of the compact Hausdorff interval. This uses the chosen CG
product, including its compactly generated topology.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory
open scoped MonoidalCategory Topology

universe u v

namespace HigherToposTheory.TopologicalCategory

noncomputable section

private abbrev value {X Y : CompactlyGeneratedWeakHausdorff.{u}} (f : X ⟶ Y) : C(X.obj, Y.obj) :=
  ConcreteCategory.hom f.hom

private def intervalCG : CompactlyGeneratedWeakHausdorff.{u} :=
  ⟨CompactlyGenerated.of (ULift.{u} unitInterval), isWeakHausdorff_of_t2 _⟩

private def intervalMap {X : CompactlyGeneratedWeakHausdorff.{u}} {x y : X.obj} (p : Path x y) :
    intervalCG.{u} ⟶ X :=
  cgHom ⟨fun t ↦ p t.down, p.continuous.comp continuous_uliftDown⟩

variable {C : TopologicalCategory.{u, v}}

/-- The space of morphisms between the two original objects. -/
abbrev homSpace (x y : C) := (x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y).obj

/-- The identity point of the enriched hom space. -/
def identityPoint (x : C) : homSpace x x :=
  value (eId CompactlyGeneratedWeakHausdorff.{u} x) PUnit.unit

/-- Apply enriched composition to a pair of points of the two hom spaces. -/
def composePoints {x y z : C} (f : homSpace x y) (g : homSpace y z) : homSpace x z :=
  value (eComp CompactlyGeneratedWeakHausdorff.{u} x y z) (f, g)

/-- A pair of paths gives equal classes of composites. -/
theorem composePoints_path {x y z : C} {f f' : homSpace x y} {g g' : homSpace y z}
    (p : Path f f') (q : Path g g') :
    ZerothHomotopy.mk (composePoints f g) = ZerothHomotopy.mk (composePoints f' g') := by
  let pair := CartesianMonoidalCategory.lift
    (intervalMap (X := x ⟶[CompactlyGeneratedWeakHausdorff.{u}] y) p)
    (intervalMap (X := y ⟶[CompactlyGeneratedWeakHausdorff.{u}] z) q)
  let h := value (pair ≫ eComp CompactlyGeneratedWeakHausdorff.{u} x y z)
  apply ZerothHomotopy.sound
  exact {
    toFun := fun t ↦ h (ULift.up t)
    continuous_toFun := h.continuous.comp continuous_uliftUp
    source' := by
      change composePoints (p 0) (q 0) = _
      rw [p.source, q.source]
    target' := by
      change composePoints (p 1) (q 1) = _
      rw [p.target, q.target] }

/-- Apply composition to path components of the two hom spaces. -/
@[expose] def compClasses {x y z : C} :
    ZerothHomotopy (homSpace x y) → ZerothHomotopy (homSpace y z) →
      ZerothHomotopy (homSpace x z) :=
  ZerothHomotopy.lift (fun f ↦
    ZerothHomotopy.lift (fun g ↦ ZerothHomotopy.mk (composePoints f g))
      (fun _ _ q ↦ composePoints_path (Path.refl f) q)) (by
    intro f f' p
    funext g
    induction g with
    | mk g => exact composePoints_path p (Path.refl g))

/-- The objects of the homotopy category are exactly the original objects. -/
@[expose] def HomotopyCategory (C : TopologicalCategory.{u, v}) := C.Obj

/-- Composition descends to path components. The representatives satisfy the
category laws by evaluating the enriched laws at the corresponding points. -/
instance homotopyCategoryCategory (C : TopologicalCategory.{u, v}) :
    Category.{u} (HomotopyCategory C) where
  Hom x y := ZerothHomotopy (homSpace (C := C) x y)
  id x := ZerothHomotopy.mk (identityPoint (C := C) x)
  comp := compClasses
  id_comp := by
    intro x y f
    induction f with
    | mk f =>
      exact congrArg (fun k ↦ ZerothHomotopy.mk (value k f))
        (e_id_comp CompactlyGeneratedWeakHausdorff.{u} (C := C.Obj) x y)
  comp_id := by
    intro x y f
    induction f with
    | mk f =>
      exact congrArg (fun k ↦ ZerothHomotopy.mk (value k f))
        (e_comp_id CompactlyGeneratedWeakHausdorff.{u} (C := C.Obj) x y)
  assoc := by
    intro w x y z f g h
    induction f with
    | mk f =>
      induction g with
      | mk g =>
        induction h with
        | mk h =>
          exact congrArg (fun k ↦ ZerothHomotopy.mk (value k (f, g, h)))
            (e_assoc CompactlyGeneratedWeakHausdorff.{u} (C := C.Obj) w x y z)

/-- Regard an original object as an object of the homotopy category. -/
abbrev toHo (x : C) : HomotopyCategory C := x

/-- Take the path component of a point in a hom space. -/
@[expose] def classOf {x y : C} (f : homSpace x y) : toHo x ⟶ toHo y :=
  ZerothHomotopy.mk f

theorem classOf_eq_iff {x y : C} (f g : homSpace x y) :
    classOf f = classOf g ↔ Joined f g :=
  ⟨Quotient.exact, fun h ↦ ZerothHomotopy.sound h.somePath⟩

theorem classOf_identityPoint (x : C) : classOf (identityPoint x) = 𝟙 (toHo x) := rfl

theorem classOf_composePoints {x y z : C} (f : homSpace x y) (g : homSpace y z) :
    classOf (composePoints f g) = classOf f ≫ classOf g := rfl

/-- Evaluate an underlying morphism at the unique point of the tensor unit. -/
def underlyingPoint {x y : C}
    (f : ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} x ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} y) : homSpace x y :=
  value (ForgetEnrichment.homTo CompactlyGeneratedWeakHausdorff.{u} f) PUnit.unit

/-- Send a morphism out of the one-point tensor unit to its path component. -/
@[expose] def toHomotopyCategory (C : TopologicalCategory.{u, v}) :
    ForgetEnrichment CompactlyGeneratedWeakHausdorff.{u} C ⥤ HomotopyCategory C where
  obj x := toHo (ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} x)
  map {x y} f := classOf (underlyingPoint
    (x := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} x)
    (y := ForgetEnrichment.to CompactlyGeneratedWeakHausdorff.{u} y) f)
  map_id x := by
    exact congrArg (fun k ↦ classOf (C := C) (value k PUnit.unit))
      (ForgetEnrichment.homTo_id CompactlyGeneratedWeakHausdorff.{u} x)
  map_comp _ _ := by rfl

theorem toHomotopyCategory_map {x y : C}
    (f : ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} x ⟶
      ForgetEnrichment.of CompactlyGeneratedWeakHausdorff.{u} y) :
    (toHomotopyCategory C).map f = classOf (underlyingPoint f) := by
  rfl

end

end HigherToposTheory.TopologicalCategory
