module

public import HigherToposTheory.Chapter7.WielandSeedKernelLimit
import HigherToposTheory.Chapter7.WielandSingleTowerBounds
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Limit comparison for a single supported coordinate

For HTT Warning 7.2.2.31, uniqueness of the nonzero coordinate supplies the
finite grades and degree bound needed for cyclic nullity.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
open StartTower JointTower SeedKernel

/-- Extend the chosen initial comparison to the limit under joint generation.
Every pointed map from the cyclic nerve to this limit is relatively nullhomotopic. -/
theorem limit_of_kernel {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)
    (i : Σ k, (input z 0).grade k)
    (hu : ∀ j : Σ k, (input z 0).grade k, j.2 ≠ 0 → j = i)
    (hk : E.R.Kernel) (hg : JointGeneration (input z 0) 0 z) :
    ∃ (S : ∀ s, Compared (input z 0) 0 z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R hk ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      (∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hp : g.app _ b2 = f.app _ z),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hp).Homotopy
          RelativeMorphism.const)) := by
  obtain ⟨S, L, f, hzero, hstep, hπ, hpoint, hnull⟩ :=
    exists_evaluated_limit E (E.kernel_iff.mp hk) hg
  obtain ⟨hfin, hbound⟩ := bounds i hu
  exact ⟨S, L, f, hzero, hstep, hπ, hpoint, hnull hfin hbound⟩

end HigherToposTheory.WielandTower.SingleTower
