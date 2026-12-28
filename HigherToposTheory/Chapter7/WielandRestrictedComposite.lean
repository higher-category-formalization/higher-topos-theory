module

public import HigherToposTheory.Chapter7.WielandGEMKan
public import HigherToposTheory.Chapter7.WielandProductNull
public import HigherToposTheory.Chapter7.WielandRelativeComposition

/-!
# Restricting the next Wieland obstruction

In the tower for HTT Warning 7.2.2.31, the connecting map restricts the
attachment to a chosen representative up to pointed homotopy. A contraction
after that representative thus gives a contraction on the connecting product.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y Z W : SSet.{0}} {x : X _⦋0⦌}
    {u : X ⟶ Y} {a : Y ⟶ Z} {r : X ⟶ Z}

/-- Transport a pointed contraction across the comparison on the restricted source. -/
theorem relCylinder_restricted_composite {w : W _⦋0⦌} {g : Z ⟶ W} [W.KanComplex]
    (hc : RelCylinder (.ofSimplex x) (u ≫ a) r)
    (hn : RelCylinder (.ofSimplex x) (r ≫ g) (SSet.const w)) :
    RelCylinder (.ofSimplex x) (u ≫ a ≫ g) (SSet.const w) := by
  rw [← Category.assoc]
  exact (hc.postcomp g).trans_kan hn

/-- The restricted composite preserves the basepoint and represents zero in
every coordinate of the target product. -/
theorem pointRep_restricted_composite {ι : Type} {d : ι → ℕ} {g : Z ⟶ gem d}
    (hc : RelCylinder (.ofSimplex x) (u ≫ a) r)
    (hn : RelCylinder (.ofSimplex x) (r ≫ g) (SSet.const (gemPoint d))) :
    ∃ hf : (u ≫ a ≫ g).app _ x = gemPoint d, ∀ i,
      pointRep x ((u ≫ a ≫ g) ≫ gemProjection d i)
        (congrArg ((gemProjection d i).app _) hf) = 0 := by
  let _ := gem_kanComplex d
  have h := relCylinder_restricted_composite hc hn
  have hf : (u ≫ a ≫ g).app _ x = gemPoint d := by
    simpa using congrArg (fun k => k.app _ ⟨x, Subcomplex.mem_ofSimplex_obj x⟩) h.agree
  exact ⟨hf, (relCylinder_gem_zero_iff_pointRep x d _ hf).mp h⟩

end HigherToposTheory.WielandTower
