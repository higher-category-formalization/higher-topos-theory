module

public import HigherToposTheory.Chapter7.WielandTowerClasses
public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Pointed classes and relative cylinders

For the mapping path fiber argument in HTT Warning 7.2.2.31, postcomposition
must preserve the basepoint class and compose on the quotient. A single
relative cylinder gives equality of classes in any target. Recovering a
cylinder from a null class uses the Kan condition.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.WielandTower

variable {X Y Z W : SSet.{u}} {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌} {w : W _⦋0⦌}

/-- Successive pointed postcompositions act by the composite on every class. -/
theorem pushClass_comp (q : Y ⟶ Z) (hq : q.app _ y = z) (r : Z ⟶ W) (hr : r.app _ z = w)
    (c : PClass x y) :
    pushClass r hr (pushClass q hq c) = pushClass (q ≫ r) ((congrArg (r.app _) hq).trans hr) c := by
  obtain ⟨f, rfl⟩ := c.eq_homotopyClass
  rfl

/-- Pointed postcomposition preserves the class of the constant map. -/
theorem pushClass_const (q : Y ⟶ Z) (hq : q.app _ y = z) :
    pushClass (x := x) q hq RelativeMorphism.const.homotopyClass =
      RelativeMorphism.const.homotopyClass := by
  rw [pushClass_mk]
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  change SSet.const y ≫ q = SSet.const z
  rw [SSet.const_comp, hq]

/-- A cylinder fixed at the basepoint identifies the two pointed classes. -/
theorem class_eq_of_rel (f g : PMap x y) (h : Rel (.ofSimplex x) f.map g.map) :
    f.homotopyClass = g.homotopyClass := by
  obtain ⟨H⟩ := (rel_iff f g).mp h
  exact H.eq

/-- A pointed map into a Kan complex represents the constant class exactly
when it admits a single pointed cylinder to the constant map. -/
theorem null_class_iff_rel [Y.KanComplex] (f : PMap x y) :
    f.homotopyClass = RelativeMorphism.const.homotopyClass ↔
      Rel (.ofSimplex x) f.map (SSet.const y) :=
  ⟨fun h => (rel_iff f RelativeMorphism.const).mpr (homotopy_of_class_eq _ _ h),
    class_eq_of_rel f RelativeMorphism.const⟩

end HigherToposTheory.WielandTower
