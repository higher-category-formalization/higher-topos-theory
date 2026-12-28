module

public import HigherToposTheory.Chapter7.WielandFirstObstruction
public import HigherToposTheory.Chapter7.WielandFundamentalSquare
public import HigherToposTheory.Chapter7.WielandUnaryDecomposable
import HigherToposTheory.Chapter7.WielandKernelNull
import HigherToposTheory.Chapter7.WielandFirstDecomposable
import HigherToposTheory.Chapter7.WielandSuspensionKernel

/-!
# The first projection obstruction and the unary suspension kernel

For HTT Warning 7.2.2.31, test the chosen differential on families from
arbitrary pointed simplicial sets. The projection must be pointed null.
A second stage still requires vanishing on the whole first stage.

For unary generation, the first possible product degree gives a separate
test for the kernel of cohomology suspension.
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

open SimplicialEilenbergMacLane

/-- At twice the generator degree, the converse kernel inclusion is equivalent
to the kernel consisting of zero and the fundamental square. These two classes
need not be assumed distinct. -/
theorem first_kernel_test {n k : ℕ} (he : k + 1 = (n + 1) + (n + 1)) :
    (∀ a, unarySuspension n k a = 0 → UnaryDecomposable (n + 1) (k + 1) a) ↔
      ∀ a, unarySuspension n k a = 0 ↔ a = 0 ∨
        cast (congrArg (PointH (zeroVertex (ZMod 2) (n + 1))) he) a = fundamentalSquare (n + 1) := by
  have classify {j : ℕ} (e : j = (n + 1) + (n + 1))
      (a : PointH (zeroVertex (ZMod 2) (n + 1)) j) :
      UnaryDecomposable (n + 1) j a ↔ a = 0 ∨
        cast (congrArg (PointH (zeroVertex (ZMod 2) (n + 1))) e) a = fundamentalSquare (n + 1) := by
    subst j
    exact first_decomposable (Nat.succ_pos n) a
  constructor
  · intro h a
    exact (unary_kernel_iff_decomposable h a).trans (classify he a)
  · intro h a ha
    exact (classify he a).mpr ((h a).mp ha)

end HigherToposTheory.WielandTower
