module

import HigherToposTheory.Chapter7.WielandJointTowerAssembly
import HigherToposTheory.Chapter7.WielandJointTowerLimit

/-!
# A comparison with the pointed tower limit under joint generation

For HTT Warning 7.2.2.31, only the initial comparison carries an explicit
kernel hypothesis. Joint generation propagates it through the tower.
-/

open CategoryTheory Limits SSet Simplicial

namespace HigherToposTheory.WielandTower.JointTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

example {M : UnstableModule} {t : ℕ} {Z : SSet.{0}} {z : Z _⦋0⦌}
    (U : Compared M t z 0) (h : JointGeneration M t z)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
    (hu : U.A = initialStage M t q hq) :
    ∃ (S : ∀ s, Compared M t z s) (L : ∀ s, StageLink (S s).A (S (s + 1)).A)
      (f : Z ⟶ limit (stageDiagram (fun s => (S s).A) L)),
      S 0 = U ∧
      (∀ s, Follows (S s) (S (s + 1)) (L s)) ∧
      (∀ s, f ≫ limit.π (stageDiagram (fun s => (S s).A) L) (Opposite.op s) = (S s).base.map) ∧
      (∀ s, stagePoint (limit.cone (stageDiagram (fun s => (S s).A) L)) (f.app _ z) s =
        (S s).A.x) ∧
      ((∀ k, Finite (M.grade k)) → ∀ {D : ℕ}, (∀ k, D < k → Subsingleton (M.grade k)) →
        ∀ (g : B2 ⟶ limit (stageDiagram (fun s => (S s).A) L)) (hg : g.app _ b2 = f.app _ z),
          Nonempty ((RelativeMorphism.ofSimplex₀ g b2 (f.app _ z) hg).Homotopy
            RelativeMorphism.const)) := by
  exact exists_limit U (extends_of_generated h) q hq hu

end HigherToposTheory.WielandTower.JointTower
