module

public import HigherToposTheory.Chapter7.WielandDoubleStep
public import HigherToposTheory.Chapter7.WielandPointedComposite
public import HigherToposTheory.Chapter7.WielandDoubleComposite
public import HigherToposTheory.Chapter7.WielandDoubleDifferential
import HigherToposTheory.Chapter7.WielandLoopDifferential
import HigherToposTheory.Chapter7.WielandResolutionPullback
import HigherToposTheory.Chapter7.WielandSuccessorTuple

/-!
# Both comparisons on a chosen first mapping fiber

Choose the initial map on products independently of the tower, then realize
the second attachment on any specified first fiber. The connecting and loop
comparisons use the same representative.
-/

public section

open CategoryTheory SSet Simplicial
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- The first attachment reads the differential on connecting classes.
For the same attachment, every loop coefficient with a primitive in positive
shifted degrees lifts. Only the initial pointed Adem hypothesis is required. -/
theorem exists_first_fiber_loops (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t))),
      MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q ∧
      ∀ {X V : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {p : V ⟶ X}
        (u : X ⟶ gem (generatorDegree M 0 (0 + t))) (_ : u.app _ x = gemPoint _)
        (f : X ⟶ gem (generatorDegree M 1 (0 + t))) (_ : u ≫ q = f)
        (e : FiberStep p f x v (gemPoint _)),
      ∃ (r : V ⟶ gem (generatorDegree M 2 (1 + t)))
        (hr : r.app _ v = gemPoint _),
      (∀ b : ((projectiveResolution M).P 1).Hom (positivePolynomialTensor (single (1 + t))),
        cyclicDetection M 2 (1 + t)
          (pushClass r hr (e.connect b2 (loopCochain M 0 t b))) =
            BrownGitler.precomp ((projectiveResolution M).d 1) b) ∧
      ∀ (b : ((projectiveResolution M).P 1).Hom (positivePolynomialTensor (single (2 + t))))
        (a : ((projectiveResolution M).P 2).Hom (positivePolynomialTensor (single (2 + t)))),
        (∀ i : Σ k, (syzygy M 2).grade k, 2 + t < i.1 →
          b.map i.1 ((kerIn (coverMap (syzygy M 1))).map i.1 i.2) =
            a.map i.1 (freeGen (coverDegrees M 2) i)) →
        ∃ l : PClass b2 (loopPoint v),
          pushClass (loopMap r _ _ hr) (loopMap_point r _ _ hr) l = loopCochain M 1 t a := by
  obtain ⟨q, g, hq, hg, hnull, hd⟩ := exists_consecutive_double M 0 (0 + t) h
  refine ⟨q, hq, ?_⟩
  intro X V x v p u hu f hf e
  obtain ⟨r, hr, hact, hloop⟩ := exists_double_step e _ g hg.point
    (pointedComposite_transport u hu q f hf g hnull)
    (outgoing_degrees M 0 t)
  refine ⟨r, hr, ?_, fun b a ha =>
    hloop (loopCoefficientEquiv M 1 t a) (doubleReads_differential M 0 t hd b a ha)⟩
  intro b
  obtain ⟨a, hl, ha⟩ := exists_loop_differential M 0 t hg b
  apply (cyclicDetection_eq_iff_of_reads M 2 (1 + t) _
    (reads_differential M 1 (1 + t) ha)).mpr
  intro i _
  exact hact _ a hl i

end HigherToposTheory.WielandTower
