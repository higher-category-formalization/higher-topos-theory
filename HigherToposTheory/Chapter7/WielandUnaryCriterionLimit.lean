module

public import HigherToposTheory.Chapter7.WielandSeedKernelLimit
public import HigherToposTheory.Chapter7.WielandUnaryCriterionKernel
import HigherToposTheory.Chapter7.WielandSeedKernelChoose

/-!
# Limit comparison under supported unary generation

For HTT Warning 7.2.2.31, concentration supplies the kernel condition for
the evaluated seed. Joint generation extends its comparison to the limit.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.UnaryCriterion

open ClassifyingSteenrod
open StartTower JointTower SeedKernel

variable {X : SSet.{0}}

/-- Choose an evaluated seed and a map to the tower limit realizing its comparison.
For finite bounded grades, every pointed map from the cyclic nerve to the limit
is relatively nullhomotopic. -/
theorem exists_limit (x : X _⦋0⦌) (hu : SupportedUnary x) (hc : Concentrated x)
    (hg : JointGeneration (input x 0) 0 x) :
    ∃ (E : Evaluated x) (h : E.Generated)
      (S : ∀ s, Compared (input x 0) 0 x s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : X ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R (E.kernel_iff.mpr h) ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ x) s =
        (S s).A.x) ∧
      ((∀ k, Finite ((input x 0).grade k)) → ∀ {D : ℕ},
        (∀ k, D < k → Subsingleton ((input x 0).grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hp : g.app _ b2 = f.app _ x),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ x) hp).Homotopy
            RelativeMorphism.const)) := by
  obtain ⟨E⟩ := exists_evaluated x
  have h := E.kernel_iff.mp ((kernel_iff E hu).mpr hc)
  exact ⟨E, h, SeedKernel.exists_evaluated_limit E h hg⟩

end HigherToposTheory.WielandTower.UnaryCriterion
