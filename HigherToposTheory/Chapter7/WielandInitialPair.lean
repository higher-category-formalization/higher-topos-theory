module

public import HigherToposTheory.Chapter7.WielandNullComposite
public import HigherToposTheory.Chapter7.WielandSecondAttachment

/-!
# Two attaching maps at the start of the cyclic nerve tower

Use the resolution to choose the first product map and the outgoing
matrix together. The resulting nullhomotopy supplies the second map on
the actual mapping fiber. The only relation hypothesis here concerns
pointed cocycle classes on the initial product.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)

/-- The mapping fiber itself, with its canonical projection, forms a tower step. -/
def canonicalFiberStep :
    FiberStep (fiberProj f y (pathStart Y) (pathEnd Y)) f x (fiberPoint f x y hf) y where
  pointed := hf
  iso := Iso.refl _
  point := rfl
  over := Category.id_comp _

/-- The first two maps and the full coefficient comparison on the connecting
classes of the first fiber. No choice of nullhomotopy is an input. -/
theorem exists_initial_pair (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (r : fiberOf q (gemPoint _) (pathStart _) (pathEnd _) ⟶ gem (generatorDegree M 2 (1 + t)))
      (hr : r.app _ (fiberPoint q (gemPoint _) (gemPoint _) hq.point) = gemPoint _),
      ∀ b : ((projectiveResolution M).P 1).Hom (positivePolynomialTensor (single (1 + t))),
        cyclicDetection M 2 (1 + t)
          (pushClass r hr ((canonicalFiberStep q _ _ hq.point).connect b2 (loopCochain M 0 t b))) =
            BrownGitler.precomp ((projectiveResolution M).d 1) b := by
  obtain ⟨q, g, hq, hg, hnull⟩ := exists_consecutive_maps M 0 (0 + t) h
  exact ⟨q, hq, exists_next_attachment M 0 t (canonicalFiberStep q _ _ hq.point) hg hnull⟩

end HigherToposTheory.WielandTower
