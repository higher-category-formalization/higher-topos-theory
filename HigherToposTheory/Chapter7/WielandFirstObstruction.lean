module

public import HigherToposTheory.Chapter7.WielandRestrictedLink
public import HigherToposTheory.Chapter7.WielandEvaluatedInitial
import HigherToposTheory.Chapter7.WielandEvaluatedSuccessor
import HigherToposTheory.Chapter7.WielandInitialPair

/-!
# The next obstruction on the first connecting product

The lower representative reads the shifted evaluation. This allows the
next differential to kill its composite while retaining the descent data
required to attach the next stage. Restriction to the connecting product
does not assert vanishing on the whole mapping fiber.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

private theorem compatible_triple (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem)
    (h' : (pointedSquares (gemPoint (generatorDegree M 1 (1 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (p : gem (generatorDegree M 1 (0 + t)) ⟶ gem (generatorDegree M 2 (0 + t)))
      (r : gem (generatorDegree M 1 (1 + t)) ⟶ gem (generatorDegree M 2 (1 + t)))
      (g : gem (generatorDegree M 2 (1 + t)) ⟶ gem (generatorDegree M 3 (1 + t)))
      (b : gem (generatorDegree M 2 (1 + t + 1)) ⟶ gem (generatorDegree M 3 (1 + t + 1))),
      MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q ∧
      p.app _ (gemPoint _) = gemPoint _ ∧
      MatrixAction (coverDegrees M 1) (coverDegrees M 2) (1 + t) (kernelVectors M 1) r ∧
      RelCylinder (.ofSimplex (gemPoint _)) (q ≫ p) (SSet.const (gemPoint _)) ∧
      UnitDescentPair (coverDegrees M 1) (coverDegrees M 2) (0 + t) p r ∧
      MatrixAction (coverDegrees M 2) (coverDegrees M 3) (1 + t) (kernelVectors M 2) g ∧
      MatrixAction (coverDegrees M 2) (coverDegrees M 3) (1 + t + 1) (kernelVectors M 2) b ∧
      RelCylinder (.ofSimplex (gemPoint _)) (r ≫ g) (SSet.const (gemPoint _)) ∧
      UnitDescentPair (coverDegrees M 2) (coverDegrees M 3) (1 + t) g b := by
  rw [Nat.one_add, generatorDegree_eq] at h'
  rw [Nat.one_add, generatorDegree_eq M 1 (0 + t), generatorDegree_eq M 2 (0 + t),
    generatorDegree_eq M 1 t.succ, generatorDegree_eq M 2 t.succ, generatorDegree_eq M 3 t.succ,
    generatorDegree_eq M 2 (t.succ + 1), generatorDegree_eq M 3 (t.succ + 1)]
  rw [Nat.zero_add] at h ⊢
  obtain ⟨q, p, r, hq, hp, hr, hn, hd, A, _, hrp, he⟩ :=
    exists_evaluated_initial M 0 t h h'
  obtain ⟨g, b, hg, hb, hz, hu⟩ := exists_evaluated_successor M 0 (t + 1) r hrp A he
  exact ⟨q, p, r, g, b, hq, hp.point, hr, hn, .mk hd, hg, hb, hz, hu⟩

/-- The differential chosen for a second link already kills the first attachment
on the connecting product. Its full pointed nullity would give the link. -/
theorem exists_first_restricted_obstruction (M : UnstableModule) (t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M 0 (0 + t)))).Adem)
    (h' : (pointedSquares (gemPoint (generatorDegree M 1 (1 + t)))).Adem) :
    ∃ (q : gem (generatorDegree M 0 (0 + t)) ⟶ gem (generatorDegree M 1 (0 + t)))
      (hq : MatrixAction (coverDegrees M 0) (coverDegrees M 1) (0 + t) (kernelVectors M 0) q)
      (B : GeometricStage M t 1) (L : StageLink (initialStage M t q hq) B)
      (g : gem (generatorDegree M 2 (1 + t)) ⟶ gem (generatorDegree M 3 (1 + t))),
      MatrixAction (coverDegrees M 2) (coverDegrees M 3) (1 + t) (kernelVectors M 2) g ∧
      RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M 0 t L.e ≫ B.f ≫ g)
        (SSet.const (gemPoint _)) ∧
      (RelCylinder (.ofSimplex B.x) (B.f ≫ g) (SSet.const (gemPoint _)) →
        ∃ C, Nonempty (StageLink B C)) := by
  obtain ⟨q, p, r, g, b, hq, hp, hr, hn, hd, hg, hb, hz, hu⟩ := compatible_triple M t h h'
  let e := canonicalFiberStep q _ _ hq.point
  obtain ⟨a, ha, hc⟩ := hd.exists_attachment (loopUnit_degrees M 0 t) e hp hr.point hn
  let B : GeometricStage M t 1 := ⟨_, _, a, ha⟩
  let L : StageLink (initialStage M t q hq) B := ⟨_, e, r, hr, hc⟩
  exact ⟨q, hq, B, L, g, hg, L.restricted_and_next r hc g b hg.point hb hu hz⟩

end HigherToposTheory.WielandTower
