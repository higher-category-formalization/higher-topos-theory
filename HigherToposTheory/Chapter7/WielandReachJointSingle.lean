module

public import HigherToposTheory.Chapter7.WielandReachJointLimit
public import HigherToposTheory.Chapter7.WielandSingleTowerApplication
import HigherToposTheory.Chapter7.WielandSingleTowerKernel
import HigherToposTheory.Chapter7.WielandSingleTowerUnshift
import HigherToposTheory.Chapter7.WielandSingleTowerBounds
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# Local generation for a target with one nonzero class

For HTT Warning 7.2.2.31, fix the evaluated comparison before asking
for joint generation. Each reachable comparison needs just one extension
whose joint cohomology generates.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.ReachJoint

open SeedKernel SingleTower StartTower JointTower ClassifyingSteenrod

/-- Unary generation gives the initial kernel. The extension test then
concerns only stages reachable from that very comparison. -/
theorem single_limit {Z : SSet.{0}} {z : Z _⦋0⦌} (E : Evaluated z) (i : Σ k, PointH z k)
    (hi : i.2 ≠ 0) (hu : ∀ j : Σ k, PointH z k, j.2 ≠ 0 → j = i)
    (hgen : 0 < i.1 → ∀ k, i.1 < k → ∀ u, UnaryGenerated i.1 k u)
    (hlocal : ∀ hk : E.R.Kernel, CanContinue (compared E.R hk)) :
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
    exists_reachable_limit (compared E.R hk) (hlocal hk) E.R.q E.R.hq (compared_stage E.R hk)
  obtain ⟨hf, hb⟩ := bounds a hone
  exact ⟨hk, S, L, f, h₀, step, proj, point, hnull hf hb⟩

end HigherToposTheory.WielandTower.ReachJoint
