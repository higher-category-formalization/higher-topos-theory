module

public import HigherToposTheory.Chapter7.WielandConnectingTransport
public import HigherToposTheory.Chapter7.WielandFiberExtension
public import HigherToposTheory.Chapter7.WielandLoopDifferential
public import HigherToposTheory.Chapter7.WielandResolutionPullback
public import HigherToposTheory.Chapter7.WielandSuccessorTuple

/-!
# The cochain comparison on the next mapping fiber

The outgoing matrix is realized at the old shift. A nullhomotopy of its
composite with the current attachment lets us desuspend on the fiber.
The resulting comparison holds for the whole cochain, so in particular
it gives the generator test at stage one when the initial product is used.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable (M : UnstableModule) (s t : ℕ)
    {X V : SSet.{0}} {p : V ⟶ X} {x : X _⦋0⦌} {v : V _⦋0⦌}
    {f : X ⟶ gem (generatorDegree M (s + 1) (s + t))}
    (e : FiberStep p f x v (gemPoint _))
    {g : gem (generatorDegree M (s + 1) (s + t)) ⟶ gem (generatorDegree M (s + 2) (s + t))}
    (hg : MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + t)
      (kernelVectors M (s + 1)) g)

include hg in
/-- The attachment on a specified mapping fiber realizes the next cochain
differential on every connecting class. -/
theorem exists_next_attachment
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _))) :
    ∃ (r : V ⟶ gem (generatorDegree M (s + 2) (s + 1 + t))) (hr : r.app _ v = gemPoint _),
      ∀ b : ((projectiveResolution M).P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t))),
        cyclicDetection M (s + 2) (s + 1 + t)
          (pushClass r hr (e.connect b2 (loopCochain M s t b))) =
            BrownGitler.precomp ((projectiveResolution M).d (s + 1)) b := by
  obtain ⟨q, hq, hact⟩ := exists_connecting_action f x _ e.pointed _ g hg.point h
    (outgoing_degrees M s t)
  have hr : (e.iso.hom ≫ q).app _ v = gemPoint _ := (congrArg (q.app _) e.point).trans hq
  refine ⟨e.iso.hom ≫ q, hr, ?_⟩
  intro b
  obtain ⟨a, hl, ha⟩ := exists_loop_differential M s t hg b
  apply (cyclicDetection_eq_iff_of_reads M (s + 2) (s + 1 + t) _
    (reads_differential M (s + 1) (s + 1 + t) ha)).mpr
  intro i _
  exact hact.transfer e _ hr rfl _ a hl i

end HigherToposTheory.WielandTower
