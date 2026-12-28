module

public import HigherToposTheory.Chapter7.WielandFiniteCocycle
public import HigherToposTheory.Chapter7.WielandGEM
public import HigherToposTheory.Chapter7.WielandLocallyFinite

/-!
# Degreewise finiteness of the Eilenberg–MacLane product

In the tower construction for HTT Warning 7.2.2.31, the generator degrees
may be unbounded. Only degrees at most `n` can contribute more than one
choice of an `n`-simplex.
-/

public section

open CategoryTheory Opposite

namespace HigherToposTheory.WielandTower

/-- Finitely many generators in each degree give finitely many simplices
in each dimension of the mod-two Eilenberg–MacLane product. -/
theorem finite_gem {ι : Type} {d : ι → ℕ} (hd : LocallyFinite d)
    (k : SimplexCategoryᵒᵖ) : Finite ((gem d).obj k) :=
  hd.pi_finite (fun i => (SimplicialEilenbergMacLane.cocycles (ZMod 2) (d i) : SSet.{0}).obj k)
    k.unop.len (fun i => finite_cocycles (ZMod 2) (d i) k)
    (fun i => subsingleton_cocycles (ZMod 2) (d i) k)

end HigherToposTheory.WielandTower
