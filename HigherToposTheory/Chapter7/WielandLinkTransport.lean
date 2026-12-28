module

public import HigherToposTheory.Chapter7.WielandGeometricStage

/-!
# Transporting geometric links to a pointed diagram

The successor maps and projected limit vertex of a diagram may agree with
the chosen links and stage vertices only by equality. Transport each fiber
step together with its comparison on the entire shifted product.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {M : UnstableModule} {t : ℕ}

/-- Keep the connecting composite attached to the transported fiber step. -/
theorem StageLink.transport {s : ℕ} {A : GeometricStage M t s} {B : GeometricStage M t (s + 1)}
    (L : StageLink A B) {p : B.X ⟶ A.X} {x : A.X _⦋0⦌} {y : B.X _⦋0⦌}
    (hp : p = L.p) (hx : x = A.x) (hy : y = B.x) :
    ∃ e : FiberStep p A.f x y (gemPoint _),
      ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
          gem (generatorDegree M (s + 2) (s + 1 + t)),
        MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
          (kernelVectors M (s + 1)) r ∧
        RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t e ≫ B.f) r := by
  subst p x y
  exact ⟨L.e, L.comparison⟩

/-- Choose the fiber steps and their geometric comparisons simultaneously for
the successor maps and vertices used by the cyclic nerve criterion. -/
theorem StageLink.transportFamily (S : ∀ s, GeometricStage M t s)
    (L : ∀ s, StageLink (S s) (S (s + 1)))
    {p : ∀ s, (S (s + 1)).X ⟶ (S s).X} {x : ∀ s, (S s).X _⦋0⦌}
    (hp : ∀ s, p s = (L s).p) (hx : ∀ s, x s = (S s).x) :
    ∃ e : ∀ s, FiberStep (p s) (S s).f (x s) (x (s + 1)) (gemPoint _),
      ∀ s, ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
          gem (generatorDegree M (s + 2) (s + 1 + t)),
        MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
          (kernelVectors M (s + 1)) r ∧
        RelCylinder (.ofSimplex (gemPoint _))
          (geometricConnecting M s t (e s) ≫ (S (s + 1)).f) r := by
  have h := fun s => (L s).transport (hp s) (hx s) (hx (s + 1))
  exact ⟨fun s => (h s).choose, fun s => (h s).choose_spec⟩

end HigherToposTheory.WielandTower
