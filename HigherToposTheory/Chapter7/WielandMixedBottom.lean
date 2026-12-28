module

public import HigherToposTheory.Chapter7.WielandCochainPath
public import HigherToposTheory.Chapter7.WielandBoundaryEvaluation
import HigherToposTheory.Chapter7.WielandNormalizedCochain
import HigherToposTheory.Chapter7.WielandMixedFace

/-!
# Vanishing of a mixed cocycle in the bottom degree

For the translation obstruction in HTT Warning 7.2.2.31, the simplex
`(σ₀ x, σ₁ y)` has just one face that need not lie on a coordinate axis.
The cocycle equation therefore determines the value at `(x, y)`.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private lemma degenerate_eq_const {X Y : SSet.{0}} {n : ℕ}
    (hx : Subsingleton (X _⦋n⦌)) (a : X _⦋0⦌) (x : X _⦋n⦌) (y : Y _⦋n + 1⦌) :
    X.σ 0 x = (SSet.const a : Y ⟶ X).app _ y := by
  have h := σ_naturality_apply (SSet.const a : X ⟶ X) 0 x
  rw [hx.elim ((SSet.const a : X ⟶ X).app _ x) x] at h
  exact h.symm

/-- A closed cochain vanishing on both axes vanishes on the product if each factor
has only one simplex in the preceding degree. -/
theorem mixed_bottom_zero {X Y : SSet.{0}} (n : ℕ)
    (hx : Subsingleton (X _⦋n⦌)) (hy : Subsingleton (Y _⦋n⦌))
    (a : X _⦋0⦌) (b : Y _⦋0⦌) (p : X ⊗ Y ⟶ cochains (ZMod 2) (n + 1))
    (hp : p ≫ coboundaryToCocycles (ZMod 2) (n + 1) = emZero (n + 2))
    (hl : lift (𝟙 X) (SSet.const b) ≫ p = coZero (n + 1))
    (hr : lift (SSet.const a) (𝟙 Y) ≫ p = coZero (n + 1)) :
    p = coZero (n + 1) := by
  apply (ncEquiv _ _).injective
  apply Subtype.ext
  funext ⟨x, y⟩
  have h := boundary_evaluation p (X.σ 0 x, Y.σ 1 y)
  rw [hp] at h
  change 0 = ∑ i : Fin (n + 3), (ncEquiv _ (n + 1) p).val
    (X.δ i (X.σ 0 x), Y.δ i (Y.σ 1 y)) at h
  rw [Finset.sum_eq_single 1] at h
  · have h₁ : X.δ 1 (X.σ 0 x) = x := δ_comp_σ_succ_apply 0 x
    have h₂ : Y.δ 1 (Y.σ 1 y) = y := δ_comp_σ_self_apply 1 y
    rw [h₁, h₂] at h
    exact h.symm
  · intro i _ hi
    rcases mixed_face_zero n hx hy x y i hi with hX | hY
    · rw [hX, degenerate_eq_const hx a _ (Y.δ i (Y.σ 1 y))]
      exact congrArg (fun f ↦ (ncEquiv Y (n + 1) f).val (Y.δ i (Y.σ 1 y))) hr
    · rw [hY, degenerate_eq_const hy b _ (X.δ i (X.σ 0 x))]
      exact congrArg (fun f ↦ (ncEquiv X (n + 1) f).val (X.δ i (X.σ 0 x))) hl
  · simp

end HigherToposTheory.WielandTower
