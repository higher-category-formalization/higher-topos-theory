module

public import HigherToposTheory.Chapter7.WielandGEMBasisData
import HigherToposTheory.Chapter7.WielandCupDiagonal
import HigherToposTheory.Chapter7.WielandGEMCylinder
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Factoring a pointed map into a product of cocycle complexes

For the first projection in HTT Warning 7.2.2.31, it suffices to lift the
coordinate classes through the restricted projection, including in degree zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GEMBasis

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- If each coordinate of `p` represents a pullback along `q`, then `p` factors through
`q` up to a homotopy fixed at the basepoint. -/
theorem factor_gem {ι : Type} (e : ι → ℕ) (p : PMap x (gemPoint e)) (q : PMap x y)
    (h : ∀ i, pointPullLinear p (e i) (cls e i) ∈ LinearMap.range (pointPullLinear q (e i))) :
    ∃ g : PMap y (gemPoint e), RelCylinder (.ofSimplex x) p.map (q.map ≫ g.map) := by
  choose a ha using fun i => LinearMap.mem_range.mp (h i)
  choose f hf using fun i => (a i).eq_homotopyClass
  have hfy := fun i => (pointedMapEquiv y _ (f i)).property
  refine ⟨RelativeMorphism.ofSimplex₀ (gemLift e fun i => (f i).map) y _ (funext hfy),
    (relCylinder_gem_iff e _ _ _).2 fun i => ?_⟩
  have hp := (pointedMapEquiv x _ p).property
  have hq := (pointedMapEquiv x _ q).property
  refine pointRep_rel_of_eq x (p.map ≫ gemProjection e i) (q.map ≫ (f i).map)
    (congrArg ((gemProjection e i).app _) hp)
    ((congrArg ((f i).map.app _) hq).trans (hfy i)) ?_
  exact (ha i).symm.trans (congrArg (pointPullLinear q (e i)) (hf i).symm)

end HigherToposTheory.WielandTower.GEMBasis
