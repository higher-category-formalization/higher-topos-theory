module

public import HigherToposTheory.Chapter7.WielandPointRepresentative
public import HigherToposTheory.Chapter7.WielandCupRelative
import HigherToposTheory.Chapter7.WielandPointedMaps
public import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupDiagonal

/-!
# Cup products on pointed classes

For the initial comparison in HTT Warning 7.2.2.31, a split section must
respect products between classes of possibly different degrees. Relative
cylinders let us compute this product with any pointed representatives.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}}

/-- The cup product of two pointed classes, computed on chosen representatives. -/
noncomputable def product {x : X _⦋0⦌} {p q : ℕ} (a : PointH x p) (b : PointH x q) :
    PointH x (p + q) :=
  let F := a.eq_homotopyClass.choose
  let G := b.eq_homotopyClass.choose
  pointRep x (cupKCocycles F.map G.map)
    (cup_point x F.map G.map (pointedMapEquiv x _ F).property (pointedMapEquiv x _ G).property)

/-- Any two pointed representatives compute the product of their classes. -/
theorem product_rep (x : X _⦋0⦌) {p q : ℕ} (f : X ⟶ EM p) (g : X ⟶ EM q)
    (hf : f.app _ x = zeroVertex (ZMod 2) p) (hg : g.app _ x = zeroVertex (ZMod 2) q)
    (hc : (cupKCocycles f g).app _ x = zeroVertex (ZMod 2) (p + q)) :
    product (pointRep x f hf) (pointRep x g hg) = pointRep x (cupKCocycles f g) hc := by
  let F := (pointRep x f hf).eq_homotopyClass.choose
  let G := (pointRep x g hg).eq_homotopyClass.choose
  have hF := (pointedMapEquiv x _ F).property
  have hG := (pointedMapEquiv x _ G).property
  have Hf := pointRep_rel_of_eq x F.map f hF hf (pointRep x f hf).eq_homotopyClass.choose_spec
  have Hg := pointRep_rel_of_eq x G.map g hG hg (pointRep x g hg).eq_homotopyClass.choose_spec
  obtain ⟨H⟩ := (RelCylinder.iff_homotopy
    (RelativeMorphism.ofSimplex₀ (cupKCocycles F.map G.map) x _ (cup_point x F.map G.map hF hG))
    (RelativeMorphism.ofSimplex₀ (cupKCocycles f g) x _ hc)).mp (cup_relative Hf Hg)
  exact H.eq

end HigherToposTheory.WielandTower.SeedCup
