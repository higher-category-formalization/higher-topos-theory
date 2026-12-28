module

public import HigherToposTheory.Chapter7.WielandVertexMixEval
public import HigherToposTheory.Chapter7.WielandSeedCupProduct
import HigherToposTheory.Chapter7.WielandZeroGEMMul
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Vertex evaluation of pointed cup products

For the degree-zero interpolation argument in HTT Warning 7.2.2.31, each
vertex gives a multiplicative function on pointed cohomology.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SeedCup SimplicialEilenbergMacLane

/-- Evaluating a degree-zero cup product multiplies the two vertex values. -/
theorem ev_product {X : SSet.{0}} {x : X _⦋0⦌} (a b : PointH x 0) (y : X _⦋0⦌) :
    ev (product a b) y = ev a y * ev b y := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  have hf : f.map.app _ x = zeroVertex (ZMod 2) 0 := (pointedMapEquiv x _ f).property
  have hg : g.map.app _ x = zeroVertex (ZMod 2) 0 := (pointedMapEquiv x _ g).property
  change ev (product (pointRep x f.map hf) (pointRep x g.map hg)) y =
    ev (pointRep x f.map hf) y * ev (pointRep x g.map hg) y
  rw [product_rep x _ _ hf hg (cup_point x _ _ hf hg), ev_rep, ev_rep, ev_rep]
  exact ZeroGEM.emEval_cup_zero f.map g.map y

end HigherToposTheory.WielandTower.VertexMix
