module

public import HigherToposTheory.Chapter7.WielandSeedCupProduct
import HigherToposTheory.Chapter7.WielandCylinderAdd
import HigherToposTheory.Chapter7.WielandPointedMaps
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Right additivity of the pointed cup product

For the spanning family in the Wieland comparison (HTT Warning 7.2.2.31),
fix the first factor and extend product identities by addition in the second.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedBasis

open SeedCup SimplicialEilenbergMacLane SimplicialSteenrod

variable {X : SSet.{0}} {x : X _⦋0⦌} {p q : ℕ}

private lemma cup_add_right (f : X ⟶ EM p) (g g' : X ⟶ EM q) :
    cupKCocycles f (emAdd g g') = emAdd (cupKCocycles f g) (cupKCocycles f g') := by
  ext m y
  apply Subtype.ext
  apply Subtype.ext
  exact cupKFun_add_right (p := p) (q := q) (k := 0) (N := p + q) rfl
    (f.app m y).1.1 (g.app m y).1.1 (g'.app m y).1.1

private lemma representative (a : PointH x p) :
    ∃ (f : X ⟶ EM p) (hf : f.app _ x = zeroVertex (ZMod 2) p), pointRep x f hf = a := by
  obtain ⟨F, rfl⟩ := a.eq_homotopyClass
  exact ⟨F.map, (pointedMapEquiv x _ F).property, rfl⟩

/-- The pointed cup product preserves sums in its second argument in all degrees. -/
theorem product_add_right (a : PointH x p) (b b' : PointH x q) :
    product a (b + b') = product a b + product a b' := by
  obtain ⟨f, hf, rfl⟩ := representative a
  obtain ⟨g, hg, rfl⟩ := representative b
  obtain ⟨g', hg', rfl⟩ := representative b'
  have hsum := emAdd_point hg hg'
  have h := cup_point x f g hf hg
  have h' := cup_point x f g' hf hg'
  rw [← pointRep_add x g hg g' hg' hsum,
    product_rep x f _ hf hsum (cup_point x f _ hf hsum),
    product_rep x f g hf hg h, product_rep x f g' hf hg' h',
    ← pointRep_add x _ h _ h' (emAdd_point h h')]
  simp only [cup_add_right]

end HigherToposTheory.WielandTower.SeedBasis
