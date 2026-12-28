module

public import HigherToposTheory.Chapter7.WielandStartTowerLimit
public import HigherToposTheory.Chapter7.WielandFiniteInputApplication
public import HigherToposTheory.Chapter7.WielandStartTowerBounds

/-!
# Cyclic nullity at the limit for finite simplicial inputs

For HTT Warning 7.2.2.31, finite simplicial inputs supply the cohomology bounds.
The initial kernel criterion and joint generation are separate hypotheses.
-/

public section

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.FiniteInput

open StartTower JointTower ClassifyingSteenrod

/-- Finite simplicial inputs require no additional cohomology bounds. -/
theorem exists_finite_limit {Z : SSet.{0}} [Z.Finite] (z : Z _⦋0⦌) (t : ℕ)
    (hk : ∀ R : Seed z t, R.Kernel) (hg : JointGeneration (input z t) t z) :
    ∃ (S : ∀ s, Compared (input z t) t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) =
        (S s).base.map) ∧
      ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (h : g.app _ b2 = f.app _ z),
        Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) h).Homotopy
          RelativeMorphism.const) := by
  obtain ⟨hf, D, hd⟩ := finite_bounded z
  obtain ⟨_, _, _, S, L, f, _, _, proj, _, h⟩ := exists_start_limit z t hk hg
  exact ⟨S, L, f, proj, h (input_finite z t hf) (input_bound z t hd)⟩

end HigherToposTheory.WielandTower.FiniteInput
