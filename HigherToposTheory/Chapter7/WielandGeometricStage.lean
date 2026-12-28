module

public import HigherToposTheory.Chapter7.WielandGeometricConnecting

/-!
# Local stages of the Wieland tower

A link identifies the next stage with a mapping fiber and compares its
attachment with the resolution differential on the whole shifted product.
Neither stage requires a choice of the rest of the tower.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- A pointed stage with its outgoing attachment at shift `t` and index `s`. -/
structure GeometricStage (M : UnstableModule) (t s : ℕ) where
  X : SSet.{0}
  x : X _⦋0⦌
  f : X ⟶ gem (generatorDegree M (s + 1) (s + t))
  point : f.app _ x = gemPoint _

/-- A mapping fiber step with the relative comparison for the next attachment. -/
structure StageLink {M : UnstableModule} {t s : ℕ}
    (A : GeometricStage M t s) (B : GeometricStage M t (s + 1)) where
  p : B.X ⟶ A.X
  e : FiberStep p A.f A.x B.x (gemPoint _)
  comparison : ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
      gem (generatorDegree M (s + 2) (s + 1 + t)),
    MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
      (kernelVectors M (s + 1)) r ∧
    RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t e ≫ B.f) r

/-- The transition preserves the chosen vertices by its identification over `A.X`. -/
theorem StageLink.point {M : UnstableModule} {t s : ℕ}
    {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)} (L : StageLink A B) :
    L.p.app _ B.x = A.x := by
  rw [← L.e.over, NatTrans.comp_app, ConcreteCategory.comp_apply, L.e.point, fiberProj_fiberPoint]

/-- Start with a realization of the first resolution differential. -/
def initialStage (M : UnstableModule) (t : ℕ)
    (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
    (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q) :
    GeometricStage M t 0 :=
  ⟨_, gemPoint _, q, hq.point⟩

end HigherToposTheory.WielandTower
