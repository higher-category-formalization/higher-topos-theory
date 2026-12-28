module

public import HigherToposTheory.Chapter7.WielandSingleTowerUnary
public import HigherToposTheory.Chapter7.WielandSingleTowerLimit
import HigherToposTheory.Chapter7.WielandSingleTowerKernel
import HigherToposTheory.Chapter7.WielandSingleTowerUnshift
import HigherToposTheory.Chapter7.WielandSeedKernelChoose

/-!
# The comparison tower for a single pointed class

For HTT Warning 7.2.2.31, the unique nonzero pointed class gives both
the cohomology bounds and detection of the projected generator. Generation
of higher operations is needed only for a positive generator degree.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleTower

open StartTower JointTower SeedKernel ClassifyingSteenrod

/-- Construct the comparison to the limit under unary and joint generation.
The nullhomotopy conclusion concerns the limit of the constructed tower. -/
theorem exists_single_limit {Z : SSet.{0}} (z : Z _⦋0⦌) (i : Σ k, PointH z k)
    (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i)
    (hgen : 0 < i.1 → ∀ k, i.1 < k → ∀ u, UnaryGenerated i.1 k u)
    (hg : JointGeneration (input z 0) 0 z) :
    ∃ (E : Evaluated z) (hk : E.R.Kernel)
      (S : ∀ s, Compared (input z 0) 0 z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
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
  obtain ⟨E⟩ := exists_evaluated z
  obtain ⟨a, ha, hne, hone⟩ := input_single z i hi hu
  have h : 0 < a.1 → ∀ k, a.1 < k → ∀ u, UnaryGenerated a.1 k u := by
    rw [ha]
    exact hgen
  have hk := first_kernel E a hne hone (fun hn => higher E a hne hone hn (h hn))
  obtain ⟨S, L, f, hl⟩ := limit_of_kernel E a hone hk hg
  exact ⟨E, hk, S, L, f, hl⟩

end HigherToposTheory.WielandTower.SingleTower
