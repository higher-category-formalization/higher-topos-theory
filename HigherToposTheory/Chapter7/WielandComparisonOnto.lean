module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandPointNatural

/-!
# Surjectivity of the initial Wieland comparison

For HTT Warning 7.2.2.31, the projection classes of the zeroth product
suffice to cover pointed cohomology, including degree zero.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

/-- If the evaluation hits every shifted class on a generator of the free cover,
a pointed map reading that evaluation induces a surjection in every degree. -/
theorem comparison_onto {Z : SSet.{0}} (z : Z _⦋0⦌) (M : UnstableModule) (t : ℕ)
    (j : Z ⟶ gem (fun i : Σ k, M.grade k => i.1 - t))
    (hj : j.app _ z = gemPoint _)
    (E : PointEvaluation z (fun i : Σ k, M.grade k => i.1) t)
    (hE : ReadsPoint z (fun i : Σ k, M.grade k => i.1) t j hj E)
    (h : ∀ k (a : (shiftedAction (pointedSquares z) t).grade k),
      ∃ b : M.grade k, E.map k (freeGen (fun i : Σ k, M.grade k => i.1) ⟨k, b⟩) = a) :
    ∀ n, Function.Surjective (pointPullLinear (RelativeMorphism.ofSimplex₀ j z _ hj) n) := by
  intro n
  rw [← Nat.add_sub_cancel n t]
  generalize he : n + t = k
  have hk : t ≤ k := by omega
  intro a
  obtain ⟨b, hb⟩ := h k (fun _ => a)
  let D := fun i : Σ k, M.grade k => i.1 - t
  exact ⟨pointRep (gemPoint D) (gemProjection D ⟨k, b⟩) rfl,
    (hE ⟨k, b⟩ hk).trans (congrFun hb hk)⟩

end HigherToposTheory.WielandTower
