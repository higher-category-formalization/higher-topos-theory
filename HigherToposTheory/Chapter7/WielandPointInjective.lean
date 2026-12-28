module

public import HigherToposTheory.Chapter7.WielandAdjustCylinder
public import HigherToposTheory.Chapter7.WielandForgetPoint

/-!
# Detecting pointed cocycle classes by ordinary homotopy

For mod-two cocycles, adjusting a homotopy at the basepoint lets ordinary
cohomology detect equality of pointed classes in every degree.
-/

public section

open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}}

/-- Two pointed cocycles represent the same pointed class exactly when their
underlying maps are simplicially homotopic. -/
theorem pointClass_eq_iff_homotopy (x : X _⦋0⦌) {n : ℕ}
    (f g : PMap x (zeroVertex (ZMod 2) n)) :
    f.homotopyClass = g.homotopyClass ↔ Nonempty (SSet.Homotopy f.map g.map) := by
  constructor
  · intro h
    have e := congrArg (forgetPoint x n) h
    rw [forgetPoint_mk, forgetPoint_mk] at e
    exact Quotient.exact e
  · intro h
    obtain ⟨H⟩ := based_of_homotopy x f g h
    exact H.eq

/-- Forgetting the basepoint embeds pointed classes into ordinary cohomology. -/
theorem forgetPoint_injective (x : X _⦋0⦌) (n : ℕ) :
    Function.Injective (forgetPoint x n) := by
  intro a b
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  rw [forgetPoint_mk, forgetPoint_mk, pointClass_eq_iff_homotopy]
  exact Quotient.exact

end HigherToposTheory.WielandTower
