module

public import HigherToposTheory.Chapter7.WielandFirstObstruction
import HigherToposTheory.Chapter7.WielandKernelNull

/-!
# The first obstruction on the kernel of the projection

For HTT Warning 7.2.2.31, test the chosen differential on families from
arbitrary pointed simplicial sets. The projection must be pointed null.
A second stage still requires vanishing on the whole first stage.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- The same differential kills every family in the pointed projection kernel
and supplies the successor test on the whole stage. -/
theorem exists_first_kernel_obstruction (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem)
    (h' : (pointedSquares (gemPoint (generatorDegree M 1 (1 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1) (L : StageLink (initialStage M t q hq) B)
      (g : gem (generatorDegree M 2 (1 + t)) ⟶ gem (generatorDegree M 3 (1 + t))),
      MatrixAction (coverDegrees M 2) (coverDegrees M 3) (1 + t) (kernelVectors M 2) g ∧
      (∀ {Z : SSet.{0}} (z : Z _⦋0⦌) (a : Z ⟶ B.X), a.app _ z = B.x →
        RelCylinder (.ofSimplex z) (a ≫ L.p) (SSet.const (gemPoint _)) →
        RelCylinder (.ofSimplex z) (a ≫ B.f ≫ g) (SSet.const (gemPoint _))) ∧
      (RelCylinder (.ofSimplex B.x) (B.f ≫ g) (SSet.const (gemPoint _)) →
        ∃ C, Nonempty (StageLink B C)) := by
  obtain ⟨q, hq, B, L, g, hg, hres, hnext⟩ := exists_first_restricted_obstruction M t h h'
  let : (initialStage M t q hq).X.KanComplex := gem_kanComplex _
  let := gem_kanComplex (generatorDegree M 3 (1 + t))
  refine ⟨q, hq, B, L, g, hg, ?_, hnext⟩
  intro Z z a ha hp
  exact L.kernel_null (B.f ≫ g) ((congrArg (g.app _) B.point).trans hg.point) hres z a ha hp

end HigherToposTheory.WielandTower
