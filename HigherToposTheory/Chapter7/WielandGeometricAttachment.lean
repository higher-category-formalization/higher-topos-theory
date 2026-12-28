module

public import HigherToposTheory.Chapter7.WielandUnitDescentComposite
public import HigherToposTheory.Chapter7.WielandUnitDescentStep
public import HigherToposTheory.Chapter7.WielandGeometricConnecting
import HigherToposTheory.Chapter7.WielandPointedComposite

/-!
# The geometric comparison on a first mapping fiber

Choose the incoming resolution map before specifying the fiber. Whenever
the attachment factors through this map, a single next attachment realizes
the shifted differential on the whole shifted product. At stage zero the
factorization is exactly the identification of the initial stage.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

/-- Realize the connecting comparison relative to the basepoint, before
testing on cyclic classes or on loop classes. -/
theorem exists_geometric_attachment (M : UnstableModule) (s t : ℕ)
    (h : (pointedSquares (gemPoint (generatorDegree M s (s + t)))).Adem) :
    ∃ q : gem (generatorDegree M s (s + t)) ⟶ gem (generatorDegree M (s + 1) (s + t)),
      MatrixAction (coverDegrees M s) (coverDegrees M (s + 1)) (s + t) (kernelVectors M s) q ∧
      ∀ {X V : SSet.{0}} {x : X _⦋0⦌} {v : V _⦋0⦌} {p : V ⟶ X}
        (u : X ⟶ gem (generatorDegree M s (s + t))) (_ : u.app _ x = gemPoint _)
        (f : X ⟶ gem (generatorDegree M (s + 1) (s + t))) (_ : u ≫ q = f)
        (e : FiberStep p f x v (gemPoint _)),
      ∃ a : V ⟶ gem (generatorDegree M (s + 2) (s + 1 + t)), a.app _ v = gemPoint _ ∧
        ∃ r : gem (generatorDegree M (s + 1) (s + 1 + t)) ⟶
            gem (generatorDegree M (s + 2) (s + 1 + t)),
          MatrixAction (coverDegrees M (s + 1)) (coverDegrees M (s + 2)) (s + 1 + t)
            (kernelVectors M (s + 1)) r ∧
          RelCylinder (.ofSimplex (gemPoint _)) (geometricConnecting M s t e ≫ a) r := by
  unfold geometricConnecting
  generalize_proofs hdeg
  revert hdeg
  rw [Nat.succ_add s t, generatorDegree_eq M (s + 1) (s + t),
    generatorDegree_eq M (s + 1) (s + t + 1), generatorDegree_eq M (s + 2) (s + t + 1)]
  intro _
  obtain ⟨q, g, r, hq, hg, hr, hn, hd⟩ := exists_consecutive_unit M s (s + t) h
  refine ⟨q, hq, ?_⟩
  intro X V x v p u hu f hf e
  obtain ⟨a, ha, hc⟩ := exists_unit_step (coverDegrees M (s + 1)) (coverDegrees M (s + 2))
    (s + t) e g r hg.point hr.point (pointedComposite_transport u hu q f hf g hn) hd
  exact ⟨a, ha, r, hr, hc⟩

end HigherToposTheory.WielandTower
