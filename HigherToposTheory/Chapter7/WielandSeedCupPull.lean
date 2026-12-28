module

public import HigherToposTheory.Chapter7.WielandSeedCupHull
import HigherToposTheory.Chapter7.WielandCupAnnihilation
import HigherToposTheory.Chapter7.WielandCupRelative
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# Pulling back generated pointed classes

For the initial comparison in HTT Warning 7.2.2.31, it suffices to check
membership in the split image on the generators once the image is closed
under sums, squares and mixed cup products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedCup

open SimplicialSteenrod

variable {W V : SSet.{0}} {w : W _⦋0⦌} {v : V _⦋0⦌}

/-- The preimage of a cup-closed family under pointed pullback is cup-closed. -/
theorem cupClosed_preimage (p : PMap w v) (P : ∀ k, PointH w k → Prop) (h : CupClosed P) :
    CupClosed (fun k a => P k (pointPullLinear p k a)) := by
  intro m n f g hf hg hc ha hb
  have hp : p.map.app _ w = v := (pointedMapEquiv w v p).property
  have hf' := (congrArg (f.app _) hp).trans hf
  have hg' := (congrArg (g.app _) hp).trans hg
  have hd := cup_point w (p.map ≫ f) (p.map ≫ g) hf' hg'
  have e : pointPullLinear p _ (pointRep v (cupKCocycles f g) hc) =
      pointRep w (cupKCocycles (p.map ≫ f) (p.map ≫ g)) hd :=
    congrArg RelativeMorphism.homotopyClass (RelativeMorphism.ext (precomp_cup p.map f g))
  rw [e]
  exact h _ _ hf' hg' hd ha hb

/-- Membership after pullback extends from generators to their entire hull. -/
theorem pull_hull (p : PMap w v) (P : ∀ k, PointH w k → Prop)
    (hz : ∀ k, P k 0) (ha : ∀ k a b, P k a → P k b → P k (a + b))
    (hs : ∀ k a, P k a → ∀ i, P (k + i) (pointSqLinear w i k a)) (hc : CupClosed P)
    (G : ∀ k, PointH v k → Prop) (hg : ∀ k a, G k a → P k (pointPullLinear p k a)) :
    ∀ k a, Hull G k a → P k (pointPullLinear p k a) := by
  intro k a h
  induction h with
  | seed h => exact hg _ _ h
  | zero k => rw [map_zero]; exact hz k
  | add _ _ ih₁ ih₂ => rw [map_add]; exact ha _ _ _ ih₁ ih₂
  | @square k a i _ ih =>
    have e : pointPullLinear p (k + i) (pointSqLinear v i k a) =
        pointSqLinear w i k (pointPullLinear p k a) := (pointedPullHom p).comm_sq i k a
    rw [e]
    exact hs _ _ ih i
  | cup f g hf hg hfg _ _ ih₁ ih₂ =>
    exact cupClosed_preimage p P hc f g hf hg hfg ih₁ ih₂

end HigherToposTheory.WielandTower.SeedCup
