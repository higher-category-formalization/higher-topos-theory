module

public import HigherToposTheory.Chapter7.WielandSeedCupProduct
public import HigherToposTheory.Chapter7.WielandSeedCupHull
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Pullback of pointed cup products

For the split section in HTT Warning 7.2.2.31, compute pullback on
representatives in two independently chosen degrees.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

variable {W V : SSet.{0}} {w : W _⦋0⦌} {v : V _⦋0⦌}

/-- Pullback along a pointed map preserves the cup product. -/
theorem pull_product (c : PMap w v) {p q : ℕ} (a : PointH v p) (b : PointH v q) :
    pointPullLinear c (p + q) (product a b) =
      product (pointPullLinear c p a) (pointPullLinear c q b) := by
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  have hf := (pointedMapEquiv v _ f).property
  have hg := (pointedMapEquiv v _ g).property
  have h : c.map.app _ w = v := (pointedMapEquiv w v c).property
  have hf' := (congrArg (f.map.app _) h).trans hf
  have hg' := (congrArg (g.map.app _) h).trans hg
  refine (congrArg (pointPullLinear c (p + q))
    (product_rep v f.map g.map hf hg (cup_point v _ _ hf hg))).trans ?_
  refine Eq.trans ?_ (product_rep w (c.map ≫ f.map) (c.map ≫ g.map) hf' hg'
    (cup_point w _ _ hf' hg')).symm
  exact congrArg RelativeMorphism.homotopyClass
    (RelativeMorphism.ext (precomp_cup c.map f.map g.map))

/-- Closure on pointed representatives is equivalent to closure on classes. -/
theorem product_closed_iff (P : ∀ k, PointH v k → Prop) :
    CupClosed P ↔ ∀ p q (a : PointH v p) (b : PointH v q),
      P p a → P q b → P (p + q) (product a b) := by
  constructor
  · intro h p q a b ha hb
    obtain ⟨f, rfl⟩ := a.eq_homotopyClass
    obtain ⟨g, rfl⟩ := b.eq_homotopyClass
    have hf := (pointedMapEquiv v _ f).property
    have hg := (pointedMapEquiv v _ g).property
    have hc := cup_point v f.map g.map hf hg
    exact (product_rep v f.map g.map hf hg hc).symm ▸ h f.map g.map hf hg hc ha hb
  · intro h p q f g hf hg hc ha hb
    rw [← product_rep v f g hf hg hc]
    exact h p q _ _ ha hb

end HigherToposTheory.WielandTower.SeedCup
