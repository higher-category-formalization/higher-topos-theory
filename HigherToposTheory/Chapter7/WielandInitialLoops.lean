module

public import HigherToposTheory.Chapter7.WielandDoubleImage
public import HigherToposTheory.Chapter7.WielandInitialPair

/-!
# Simultaneous tests on the first mapping fiber

Choose both matrices and the attachment before supplying any of the test
classes. The first comparison is unconditional once the matrices have been
chosen. The second reduces to reading the outgoing matrix on double loops.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

/-- The same second attachment realizes the cochain differential on connecting
classes and lifts every loop coefficient detected by the outgoing double loop. -/
theorem exists_initial_pair_with_loops (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (g : gem (generatorDegree M 1 (0 + t)) ⟶ gem (generatorDegree M 2 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (r : fiberOf q (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem (generatorDegree M 2 (1 + t)))
      (hr : r.app _ (fiberPoint q (gemPoint _) (gemPoint _) hq.point) = gemPoint _),
      MatrixAction (coverDegrees M 1) (coverDegrees M 2) (0 + t) (kernelVectors M 1) g ∧
      RelCylinder (.ofSimplex (gemPoint _)) (q ≫ g) (SSet.const (gemPoint _)) ∧
      (∀ b : ((projectiveResolution M).P 1).Hom (positivePolynomialTensor (single (1 + t))),
        cyclicDetection M 2 (1 + t)
          (pushClass r hr ((canonicalFiberStep q _ _ hq.point).connect b2 (loopCochain M 0 t b))) =
            BrownGitler.precomp ((projectiveResolution M).d 1) b) ∧
      ∀ a : ((projectiveResolution M).P 2).Hom (positivePolynomialTensor (single (2 + t))),
        DoubleReads (gemPoint _) (generatorDegree M 2 (0 + t)) g (generatorDegree M 2 (1 + t))
          (loopCoefficientEquiv M 1 t a) →
        ∃ l : PClass b2 (loopPoint (fiberPoint q (gemPoint _) (gemPoint _) hq.point)),
          pushClass (loopMap r _ _ hr) (loopMap_point r _ _ hr) l = loopCochain M 1 t a := by
  obtain ⟨q, g, hq, hg, hnull⟩ := exists_consecutive_maps M 0 (0 + t) h
  obtain ⟨r, hr, hact, hloop⟩ := exists_double_image q _ _ hq.point _ g hg.point hnull
    (outgoing_degrees M 0 t)
  refine ⟨q, g, hq, r, hr, hg, hnull, ?_, fun a => hloop (loopCoefficientEquiv M 1 t a)⟩
  intro b
  obtain ⟨a, hl, ha⟩ := exists_loop_differential M 0 t hg b
  apply (cyclicDetection_eq_iff_of_reads M 2 (1 + t) _
    (reads_differential M 1 (1 + t) ha)).mpr
  intro i _
  exact hact.transfer (canonicalFiberStep q _ _ hq.point) r hr (Category.id_comp r) _ a hl i

end HigherToposTheory.WielandTower
