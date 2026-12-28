module

public import HigherToposTheory.Chapter7.WielandMixedNextData
public import HigherToposTheory.Chapter7.WielandNormalizedCochain
import HigherToposTheory.Chapter7.WielandBoundaryEvaluation

/-!
# Realizing a mixed cocycle from its axis restrictions

For the second translation gap in HTT Warning 7.2.2.31, each doubly degenerate
component comes from the unique simplex in degree `k + 1`. Its value is therefore
constant, so the corresponding axis restriction controls the cochain there.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower.MixedNext

open SimplicialEilenbergMacLane

variable {X Y : SSet.{0}} {k : ℕ}

private lemma double_degenerate_eq_const (hx : Subsingleton (X _⦋k+1⦌))
    (a : X _⦋0⦌) (i : Fin (k+3)) (j : Fin (k+2)) (x : X _⦋k+1⦌) (y : Y _⦋k+3⦌) :
    X.σ i (X.σ j x) = (SSet.const a : Y ⟶ X).app _ y := by
  have h := σ_naturality_apply (SSet.const a : X ⟶ X) i (X.σ j x)
  rw [σ_naturality_apply (SSet.const a : X ⟶ X) j x, hx.elim ((SSet.const a : X ⟶ X).app _ x) x] at h
  exact h.symm

/-- A closed cochain vanishing on both axes defines mixed data one degree
above the bottom mixed degree. -/
theorem exists_mixed (hx : Subsingleton (X _⦋k+1⦌)) (hy : Subsingleton (Y _⦋k+1⦌))
    (a : X _⦋0⦌) (b : Y _⦋0⦌) (p : X ⊗ Y ⟶ cochains (ZMod 2) (k+3))
    (hp : p ≫ coboundaryToCocycles (ZMod 2) (k+3) = emZero (k+4))
    (hl : lift (𝟙 X) (SSet.const b) ≫ p = coZero (k+3))
    (hr : lift (SSet.const a) (𝟙 Y) ≫ p = coZero (k+3)) :
    ∃ F : MixedNext X Y k, ∀ x y, F.val x y = (ncEquiv _ (k+3) p).val (x, y) := by
  refine ⟨⟨fun x y ↦ (ncEquiv _ (k+3) p).val (x, y), ?_, ?_, ?_⟩, fun _ _ ↦ rfl⟩
  · intro x y
    have h := boundary_evaluation p (x, y)
    rw [hp] at h
    exact h.symm
  · intro i j x y
    rw [double_degenerate_eq_const hx a i j x y]
    exact congrArg (fun f ↦ (ncEquiv Y (k+3) f).val y) hr
  · intro i j x y
    rw [double_degenerate_eq_const hy b i j y x]
    exact congrArg (fun f ↦ (ncEquiv X (k+3) f).val x) hl

end HigherToposTheory.WielandTower.MixedNext
