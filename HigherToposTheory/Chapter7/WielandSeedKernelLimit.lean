module

public import HigherToposTheory.Chapter7.WielandSeedKernelKernel
public import HigherToposTheory.Chapter7.WielandSeedKernelStage
public import HigherToposTheory.Chapter7.WielandJointTowerAssembly
public import HigherToposTheory.Chapter7.WielandJointTowerLimit
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# The limit comparison from an evaluated seed

For HTT Warning 7.2.2.31, generation of the first projection image supplies
the kernel condition for the chosen seed. Joint generation extends this
specific comparison through the tower.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
open StartTower JointTower

/-- Realize the evaluated comparison at stage zero and all subsequent comparisons
by one pointed map to the limit. For finite bounded grades, every pointed map
from the cyclic nerve to this limit is relatively nullhomotopic. -/
theorem exists_evaluated_limit {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z)
    (h : E.Generated) (hg : JointGeneration (input z 0) 0 z) :
    ∃ (S : ∀ s, Compared (input z 0) 0 z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R (E.kernel_iff.mpr h) ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      ((∀ k, Finite ((input z 0).grade k)) → ∀ {D : ℕ},
        (∀ k, D < k → Subsingleton ((input z 0).grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hp : g.app _ b2 = f.app _ z),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hp).Homotopy
            RelativeMorphism.const)) := by
  exact JointTower.exists_limit (compared E.R (E.kernel_iff.mpr h)) (extends_of_generated hg)
    E.R.q E.R.hq (compared_stage E.R (E.kernel_iff.mpr h))

end HigherToposTheory.WielandTower.SeedKernel
