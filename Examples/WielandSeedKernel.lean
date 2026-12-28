module

import HigherToposTheory.Chapter7.WielandSeedKernelChoose
import HigherToposTheory.Chapter7.WielandSeedKernelLimit

/-!
# Keeping the evaluated first comparison in the limit

For HTT Warning 7.2.2.31, the same evaluation that witnesses generation
determines the first comparison in the tower.
-/

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.SeedKernel

open StartTower JointTower

example {Z : SSet.{0}} (z : Z _⦋0⦌) (h : ∀ E : Evaluated z, E.Generated)
    (hg : JointGeneration (input z 0) 0 z) :
    ∃ (E : Evaluated z) (S : ∀ s, Compared (input z 0) 0 z s)
      (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = compared E.R (E.kernel_iff.mpr (h E)) ∧
      ∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map := by
  obtain ⟨E⟩ := exists_evaluated z
  obtain ⟨S, L, f, h₀, _, proj, _⟩ := exists_evaluated_limit E (h E) hg
  exact ⟨E, S, L, f, h₀, proj⟩

end HigherToposTheory.WielandTower.SeedKernel
