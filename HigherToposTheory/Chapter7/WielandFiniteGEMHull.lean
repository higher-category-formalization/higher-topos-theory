module

public import HigherToposTheory.Chapter7.WielandSeedCupHull
import HigherToposTheory.Chapter7.WielandSeedCupPull

/-!
# Changing generators in pointed cohomology

For the finite products in HTT Warning 7.2.2.31, pull generators back from
each factor and then replace the factor classes by coordinate generators.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteGEM

open SeedCup

variable {X Y : SSet.{0}} {x : X _⦋0⦌} {y : Y _⦋0⦌}

/-- If the generators pull back into a hull, so do all classes they generate. -/
theorem hull_pull (p : PMap x y) (P : ∀ k, PointH x k → Prop) (G : ∀ k, PointH y k → Prop)
    (h : ∀ k a, G k a → Hull P k (pointPullLinear p k a)) :
    ∀ k a, Hull G k a → Hull P k (pointPullLinear p k a) :=
  pull_hull p (Hull P) Hull.zero (fun _ _ _ => Hull.add)
    (fun _ _ ha i => Hull.square i ha) (Hull.cupClosed P) G h

/-- Generators that already belong to a hull generate only classes in that hull. -/
theorem hull_bind (P Q : ∀ k, PointH x k → Prop) (h : ∀ k a, Q k a → Hull P k a) :
    ∀ k a, Hull Q k a → Hull P k a := by
  intro k a ha
  induction ha with
  | seed hq => exact h _ _ hq
  | zero k => exact Hull.zero k
  | add _ _ ih₁ ih₂ => exact Hull.add ih₁ ih₂
  | square i _ ih => exact Hull.square i ih
  | cup f g hf hg hc _ _ ih₁ ih₂ => exact Hull.cup f g hf hg hc ih₁ ih₂

end HigherToposTheory.WielandTower.FiniteGEM
