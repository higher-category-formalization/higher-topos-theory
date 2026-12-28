module

public import HigherToposTheory.Chapter7.WielandImageBoundLimit
public import HigherToposTheory.Chapter7.WielandImageBoundTwo
import all HigherToposTheory.Chapter7.WielandImageBoundLimit
import all HigherToposTheory.Chapter7.WielandImageBoundLink
import all HigherToposTheory.Chapter7.WielandRestrictedSpanStep
public import HigherToposTheory.Chapter7.WielandSingleTowerApplication
import HigherToposTheory.Chapter7.WielandSingleTowerKernel
import HigherToposTheory.Chapter7.WielandSingleTowerUnshift
import HigherToposTheory.Chapter7.WielandSingleTowerBounds
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Counting restrictions for a target with a single nonzero pointed class

For HTT Warning 7.2.2.31, the image of each fiber projection may be
tested without identifying generators. Only one degree can contribute.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.ImageBound

open SeedKernel SingleTower StartTower JointTower ClassifyingSteenrod ReachJoint
open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} {z : Z _⦋0⦌} {M : UnstableModule} {t s : ℕ}

/-- A compatible lift whose fiber restriction vanishes outside degree `d`
and takes at most two values there. -/
@[expose] def TwoStep (U : Compared M t z s) (d : ℕ) : Prop :=
  ∃ (B : GeometricStage M t (s + 1)) (L : StageLink U.A B),
    StageCompatible M (s + 1) t B.x B.f B.point ∧
    ∃ b : PMap z (fiberPoint B.f B.x _ B.point),
      (b.comp (projection B) (by simp) : PMap z B.x).map ≫ L.e.iso.hom = U.j.map ∧
      (∀ n, Function.Surjective (pointPullLinear (b.comp (projection B) (by simp)) n)) ∧
      (∀ n, n ≠ d → ∀ a, pointPullLinear (projection B) n a = 0) ∧
      Nonempty (Set.range (pointPullLinear (projection B) d) ↪ Bool)

/-- Compare the two values with zero and the unique nonzero class. -/
theorem TwoStep.bounded {U : Compared M t z s} {d : ℕ} (h : TwoStep U d)
    (i : Σ k, PointH z k) (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i)
    (hd : d = i.1) : Bounded U := by
  subst d
  obtain ⟨B, L, hb, b, he, hs, hz, ht⟩ := h
  exact ⟨B, L, hb, b, he, hs, small_single i hi hu (projection B) hz ht⟩

/-- A degreewise size test on reachable comparisons suffices for the
limit map and cyclic nullity at the limit. -/
theorem single_limit_of_two {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z) (i : Σ k, PointH z k)
    (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i)
    (hgen : 0 < i.1 → ∀ k, i.1 < k → ∀ u, UnaryGenerated i.1 k u)
    (hlocal : ∀ hk : E.R.Kernel, ∀ s (U : Compared (input z 0) 0 z s),
      Reach (compared E.R hk) s U → TwoStep U i.1) :
    ∃ (hk : E.R.Kernel) (S : ∀ s, Compared (input z 0) 0 z s)
      (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R hk ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hp : g.app _ b2 = f.app _ z),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hp).Homotopy
          RelativeMorphism.const) := by
  obtain ⟨a, ha, hne, hone⟩ := input_single z i hi hu
  have h : 0 < a.1 → ∀ k, a.1 < k → ∀ u, UnaryGenerated a.1 k u := by
    rw [ha]
    exact hgen
  have hk := first_kernel E a hne hone (fun hn => higher E a hne hone hn (h hn))
  obtain ⟨S, L, f, h₀, step, proj, point, hnull⟩ :=
    exists_limit_bound (compared E.R hk) (finite_single i hi hu)
      (fun s U hr => (hlocal hk s U hr).bounded i hi hu rfl) E.R.q E.R.hq (compared_stage E.R hk)
  obtain ⟨hf, hb⟩ := bounds a hone
  exact ⟨hk, S, L, f, h₀, step, proj, point, hnull hf hb⟩

end HigherToposTheory.WielandTower.ImageBound
