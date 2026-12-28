module

public import HigherToposTheory.Chapter7.WielandRelCylinder
public import HigherToposTheory.Chapter7.WielandTowerPointClasses

/-!
# Pointed homotopies and postcomposition in the Wieland tower

The pointed comparison of the connecting composite with a differential
in HTT Warning 7.2.2.31 induces equality on classes from any pointed source.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- A homotopy fixed at the basepoint preserves the action on pointed classes. -/
theorem pushClass_of_relCylinder {X Y Z : SSet.{0}}
    {x : X _⦋0⦌} {y : Y _⦋0⦌} {z : Z _⦋0⦌} {f g : X ⟶ Y}
    (hf : f.app _ x = y) (hg : g.app _ x = y)
    (h : RelCylinder (.ofSimplex x) f g) (a : PClass z x) :
    pushClass f hf a = pushClass g hg a := by
  obtain ⟨u, rfl⟩ := a.eq_homotopyClass
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy (RelativeMorphism.ofSimplex₀ f x y hf)
    (RelativeMorphism.ofSimplex₀ g x y hg)).mp h
  exact (H.precomp u (φψ := SSet.const ⟨y, Subcomplex.mem_ofSimplex_obj y⟩) (by simp)).eq

end HigherToposTheory.WielandTower
