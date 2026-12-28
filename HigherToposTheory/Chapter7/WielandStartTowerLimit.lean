module

public import HigherToposTheory.Chapter7.WielandStartTowerCompared
public import HigherToposTheory.Chapter7.WielandJointTowerAssembly
public import HigherToposTheory.Chapter7.WielandJointTowerLimit
import HigherToposTheory.Chapter7.WielandStartTowerChoose
import all HigherToposTheory.Chapter7.WielandResolutionTower

/-!
# The pointed limit for shifted cohomology

For HTT Warning 7.2.2.31, the initial kernel criterion starts the comparison
at the chosen matrix. Joint generation propagates it through the tower.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.StartTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod JointTower

/-- Choose a seed and a comparison with the pointed limit realizing every stage map.
For finite bounded grades, pointed maps from the cyclic nerve to the limit are
relatively nullhomotopic. -/
theorem exists_start_limit {Z : SSet.{0}} (z : Z _⦋0⦌) (t : ℕ)
    (hk : ∀ R : Seed z t, R.Kernel) (hg : JointGeneration (input z t) t z) :
    ∃ (R : Seed z t) (U : Compared (input z t) t z 0),
      U.A = R.stage ∧
      ∃ (S : ∀ s, Compared (input z t) t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
        (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
        S 0 = U ∧
        (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
        (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
          (S s).base.map) ∧
        (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
          (S s).A.x) ∧
        ((∀ k, Finite ((input z t).grade k)) → ∀ {D : ℕ},
          (∀ k, D < k → Subsingleton ((input z t).grade k)) →
          ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (h : g.app _ b2 = f.app _ z),
            Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) h).Homotopy
              RelativeMorphism.const)) := by
  obtain ⟨R⟩ := exists_seed z t
  obtain ⟨U, hu, _⟩ := R.exists_compared (hk R)
  exact ⟨R, U, hu, exists_limit U (extends_of_generated hg) R.q R.hq hu⟩

end HigherToposTheory.WielandTower.StartTower
