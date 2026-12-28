module

public import HigherToposTheory.Chapter7.WielandAdditiveUnit
public import HigherToposTheory.Chapter7.WielandConnectingMap

/-!
# Additive attachments on a chosen fiber step

For the tower in HTT Warning 7.2.2.31, pull the canonical attachment back
along the stage isomorphism. Its inverse in the connecting map cancels,
so the same attachment preserves both additivity and the loop comparison.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.AdditiveAttachment

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- On a chosen fiber step, the lowered attachment is additive in every grade
and realizes the prescribed representative along the connecting map. -/
theorem exists_additive_step {ι : Type} {I : ℕ → Type} [∀ k, AddCommGroup (I k)]
    (d : ι → ℕ) (t : ℕ) {X V : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {p : V ⟶ X}
    {f : X ⟶ gem (fun i => d i - t)}
    (E : FiberStep p f x v (gemPoint _))
    (g : gem (fun i => d i - t) ⟶ gem (fun j : Σ k, I k => j.1 - t))
    (r : gem (fun i => d i - (t + 1)) ⟶ gem (fun j : Σ k, I k => j.1 - (t + 1)))
    (hg : g.app _ (gemPoint _) = gemPoint _)
    (hr : r.app _ (gemPoint _) = gemPoint _)
    (h : RelCylinder (.ofSimplex x) (f ≫ g) (SSet.const (gemPoint _)))
    (ha : GradeAdditive (fun k => k - t) (gemPoint _) g hg)
    (hd : ∀ j : Σ k, I k, UnitDescent d t j.1 (g ≫ gemProjection _ j)
      (r ≫ gemProjection _ j)) :
    ∃ a : V ⟶ gem (fun j : Σ k, I k => j.1 - (t + 1)),
      ∃ ha' : a.app _ v = gemPoint _,
        AllAdditive (fun k => k - (t + 1)) v a ha' ∧
        RelCylinder (.ofSimplex (gemPoint (fun i => d i - (t + 1))))
          ((unitFamily d t ≫ E.connectMap) ≫ a) r := by
  obtain ⟨q, hq, hadd, hcomp⟩ := exists_additive_unit d t E.pointed g r hg hr h ha hd
  refine ⟨E.iso.hom ≫ q, (congrArg (q.app _) E.point).trans hq,
    hadd.pullback E.iso.hom v E.point, ?_⟩
  simpa only [FiberStep.connectMap, Category.assoc, Iso.inv_hom_id_assoc] using hcomp

end HigherToposTheory.WielandTower.AdditiveAttachment
