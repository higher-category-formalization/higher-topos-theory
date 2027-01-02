module

import HigherToposTheory.Chapter3.EnrichedModel.UnitCopower
import Mathlib.CategoryTheory.Monoidal.Closed.Types

/-!
# The unit-copower comparison for a transported monoidal functor

The right unit tensor changes the codomain presentation at every object.
These examples check the actual summand, tensor and reindexing maps.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal
open HigherToposTheory

namespace UnitCopowerMoving

noncomputable section

-- An actual nonidentity codomain family.  The right-unit tensor functor
-- wraps every type in a product by PUnit, with transported monoidal structure.
private abbrev V := Type 0
private abbrev F : V ⥤ V := tensorUnitRight V
local instance : F.Monoidal :=
  Functor.Monoidal.transport (rightUnitorNatIso V).symm
local instance : PreservesColimits F :=
  preservesColimits_of_natIso (rightUnitorNatIso V).symm

private abbrev cmp : UnitCopower.functor V ≅ F :=
  UnitCopower.comparisonIso V F

private abbrev point (X : V) (x : X) : (UnitCopower.functor V).obj X :=
  UnitCopower.ι V X x PUnit.unit

private theorem wrapped_epsilon :
    (ε F : (𝟙_ V) ⟶ F.obj (𝟙_ V)) =
      ↾(fun p : PUnit ↦ (p, PUnit.unit)) :=
  Functor.Monoidal.transport_ε (rightUnitorNatIso V).symm

private theorem read_point (X : V) (x : X) :
    cmp.hom.app X (point X x) = (x, PUnit.unit) := by
  have h := UnitCopower.ι_comparisonIso_hom_app V F X x
  rw [wrapped_epsilon] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

private theorem read_inverse (X : V) (x : X) :
    cmp.inv.app X (x, PUnit.unit) = point X x := by
  have h := ConcreteCategory.congr_hom (cmp.app X).hom_inv_id (point X x)
  change cmp.inv.app X (cmp.hom.app X (point X x)) = point X x at h
  rwa [read_point] at h

private theorem read_moved {X Y : V} (f : X ⟶ Y) (x : X) :
    cmp.hom.app Y ((UnitCopower.functor V).map f (point X x)) =
      (f x, PUnit.unit) := by
  have h := ConcreteCategory.congr_hom (UnitCopower.ι_map V f x) PUnit.unit
  change (UnitCopower.functor V).map f (point X x) = point Y (f x) at h
  rw [h, read_point]

private def flip : (Bool : V) ⟶ Bool := ↾fun b ↦ !b

example : cmp.hom.app Bool (point Bool true) = (true, PUnit.unit) :=
  read_point Bool true

example : cmp.inv.app Bool (false, PUnit.unit) = point Bool false :=
  read_inverse Bool false

example : cmp.hom.app Bool ((UnitCopower.functor V).map flip (point Bool true)) =
    (false, PUnit.unit) :=
  read_moved flip true

example : cmp.hom.app Bool ((UnitCopower.functor V).map flip (point Bool false)) =
    (true, PUnit.unit) :=
  read_moved flip false

example : (cmp.hom.app Bool ((UnitCopower.functor V).map flip (point Bool true))).1 ≠ true := by
  rw [read_moved]
  decide

-- The old actual tensor map still joins asymmetrically indexed summands.
private theorem tensor_points (x y : Bool) :
    μ (UnitCopower.functor V) Bool Bool (point Bool x, point Bool y) =
      point (Bool × Bool) (x, y) := by
  have h := ConcreteCategory.congr_hom (UnitCopower.tensorHom_μ V Bool Bool x y)
    (show (𝟙_ V) ⊗ (𝟙_ V) from (PUnit.unit, PUnit.unit))
  change μ (UnitCopower.functor V) Bool Bool (point Bool x, point Bool y) =
    point (Bool × Bool) (x, y) at h
  exact h

example : cmp.hom.app (Bool × Bool)
    (μ (UnitCopower.functor V) Bool Bool (point Bool true, point Bool false)) =
      ((true, false), PUnit.unit) := by
  rw [tensor_points, read_point]

example : cmp.hom.app (Bool × Bool)
    (μ (UnitCopower.functor V) Bool Bool (point Bool false, point Bool true)) =
      ((false, true), PUnit.unit) := by
  rw [tensor_points, read_point]

example : ε (UnitCopower.functor V) = UnitCopower.ι V _ PUnit.unit :=
  UnitCopower.ε_eq V

example : NatTrans.IsMonoidal cmp.hom := inferInstance

example (α : UnitCopower.functor V ⟶ F) [NatTrans.IsMonoidal α] :
    α = cmp.hom :=
  UnitCopower.comparisonIso_hom_unique V F α


end

end UnitCopowerMoving
