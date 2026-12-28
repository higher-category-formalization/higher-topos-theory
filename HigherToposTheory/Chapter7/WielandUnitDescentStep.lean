module

public import HigherToposTheory.Chapter7.WielandFamilyAttachment
public import HigherToposTheory.Chapter7.WielandFamilyTransport
public import HigherToposTheory.Chapter7.WielandUnitDescent

/-!
# Extending a shifted representative over a fiber step

For the tower in HTT Warning 7.2.2.31, apply the family comparison to the
loop unit on the whole shifted product and transport it to the chosen stage.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

/-- A pointed null composite and coordinatewise descent give an attachment
whose restriction along the connecting map after the unit is pointed homotopic
to the prescribed next representative. -/
theorem exists_unit_step {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    {X V : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {p : V ⟶ X}
    {f : X ⟶ gem (fun i => d i - t)}
    (E : FiberStep p f x v (gemPoint (fun i => d i - t)))
    (g : gem (fun i => d i - t) ⟶ gem (fun j => e j - t))
    (r : gem (fun i => d i - (t + 1)) ⟶ gem (fun j => e j - (t + 1)))
    (hg : g.app _ (gemPoint (fun i => d i - t)) = gemPoint (fun j => e j - t))
    (hr : r.app _ (gemPoint (fun i => d i - (t + 1))) = gemPoint (fun j => e j - (t + 1)))
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint (fun j => e j - t))))
    (hd : ∀ j, UnitDescent d t (e j) (g ≫ gemProjection (fun j => e j - t) j)
      (r ≫ gemProjection (fun j => e j - (t + 1)) j)) :
    ∃ a : V ⟶ gem (fun j => e j - (t + 1)),
      a.app _ v = gemPoint (fun j => e j - (t + 1)) ∧
      RelCylinder (.ofSimplex (gemPoint (fun i => d i - (t + 1))))
        ((unitFamily d t ≫ E.connectMap) ≫ a) r := by
  obtain ⟨q, hq, hcomp⟩ := exists_family_attachment f x _ E.pointed
    _ _ (unitShiftDegrees e t) g hg h _ (unitFamily d t) (unitFamily_point d t) r hr hd
  exact E.transfer_family _ (unitFamily d t) r q hq hcomp

end HigherToposTheory.WielandTower
