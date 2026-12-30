module

import HigherToposTheory.Chapter6.KanEilenbergMacLaneDelooping
import HigherToposTheory.Chapter2.TruncatedKanSimplexExtensions

/-!
The Kan delooping of HTT Proposition 6.3.6.6 (Milestone 4a) applied to `F = K(ℤ/2, 2)`, the
simplicial Eilenberg–MacLane complex of normalized `2`-cocycles with values in `ZMod 2`. The
complex is not contractible at the simplicial level: it has two different `2`-simplices (the
zero cocycle and the cocycle which is `1` on the nondegenerate `2`-simplex of `Δ[2]`). It is
`2`-connective and `2`-truncated in `spaces`, so the delooping theorem gives a pullback square in
`spaces` with corner `(0, 0)` equivalent to `K(ℤ/2, 2)`, final corners `(1, 0)`, `(0, 1)`, and a
`3`-truncated, `2`-connective Kan complex `B` at the corner `(1, 1)`.
-/

open CategoryTheory HomotopicalAlgebra MonoidalCategory Opposite SSet HigherToposTheory
open SimplicialEilenbergMacLane
open scoped Simplicial

noncomputable section

attribute [local instance] LeanFormalizations.Quasicategories.kanComplex_standardPoint

private abbrev K₂ : SSet.{0} := (cocycles (ZMod 2) 2 : SSet.{0})

/-- The normalized `2`-cochain on `Δ[2]` which is `1` on the nondegenerate simplex. -/
private def topCochain : (cochains (ZMod 2) 2 : SSet.{0}).obj (op ⦋2⦌) :=
  ⟨fun α ↦ by classical exact if Mono α then 1 else 0, fun α hα ↦ by simp [hα]⟩

/-- Every `3`-simplex of `Δ[2]` is degenerate, so `topCochain` is a cocycle. -/
private def topCocycle : K₂.obj (op ⦋2⦌) :=
  ⟨topCochain, by
    change cobdry topCochain.1 = 0
    funext β
    refine isNormalized_cobdry topCochain.2 β fun hβ ↦ ?_
    have := SimplexCategory.len_le_of_mono β
    simp only at this
    omega⟩

/-- The zero `2`-simplex of `K(ℤ/2, 2)`. -/
private def zeroCocycle : K₂.obj (op ⦋2⦌) :=
  ⟨⟨0, fun _ _ ↦ rfl⟩, by
    change cobdry (0 : (⦋2⦌ ⟶ ⦋2⦌) → ZMod 2) = 0
    funext β
    simp [cobdry]⟩

/-- `K(ℤ/2, 2)` has two different `2`-simplices. -/
theorem kZModTwo_two_simplices_ne : topCocycle ≠ zeroCocycle := by
  intro h
  have h₁ := congrArg (fun c : K₂.obj (op ⦋2⦌) ↦ c.1.1 (𝟙 _)) h
  simp only [topCocycle, topCochain, zeroCocycle, Pi.zero_apply] at h₁
  split_ifs at h₁ with hm
  · exact absurd h₁ (by decide)
  · exact hm inferInstance

/-- Every sphere `∂Δ[k] ⟶ K(ℤ/2, 2)` with `k ≤ 2` fills: there are no nondegenerate
`3`-simplices in `Δ[k]`. -/
private theorem hasLiftingProperty_boundary_toPoint {k : ℕ} (hk : k ≤ 2) :
    HasLiftingProperty (boundary.{0} k).ι (stdSimplex.isTerminalObj₀.from K₂) := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨l, hl⟩ := exists_cocycle_extension a (funext fun β ↦
    isNormalized_cobdry (isNormalized_restrictCochain _) β fun hβ ↦ by
      have := SimplexCategory.len_le_of_mono β
      simp only at this
      omega)
  exact ⟨⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- `K(ℤ/2, 2) ⟶ Δ[0]` is `2`-connective in `spaces`. -/
theorem kZModTwo_isNConnective :
    IsNConnective (((0 + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
      (spacesEdge (stdSimplex.isTerminalObj₀.from K₂)) := by
  rw [spacesEdge_eq_spacesEdgeOfHom]
  refine isNConnective_spacesEdgeOfHom_of_hasLiftingProperty _ _ fun k hk ↦ ?_
  have hk' : k ≤ 2 := by exact_mod_cast hk
  exact hasLiftingProperty_boundary_toPoint hk'

/-- `K(ℤ/2, 2)` is `2`-truncated. -/
theorem kZModTwo_isHomotopyTruncated : IsHomotopyTruncated ((0 + 2 : ℕ) : ℤ) K₂ :=
  (isHomotopyTruncated_iff_exists_simplex_extension _).2
    fun _ hN a ↦ exists_boundary_extension_cocycles (by omega) a

/-- **The delooping of `K(ℤ/2, 2)`** (Milestone 4a of HTT Proposition 6.3.6.6 on a moving
input). -/
theorem kZModTwo_delooping :
    ∃ (B : SSet.{0}) (_ : B.KanComplex) (σ : (Δ[1] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0}),
      IsPullbackSquare σ ∧
      Nonempty (HomotopyCategory.mk (σ.app (op ⦋0⦌) (squareTensorVertex 0 0)) ≅
        HomotopyCategory.mk (spaces.ofKan (KanCat.of K₂))) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{0}
        (σ.app (op ⦋0⦌) (squareTensorVertex 1 0)) ∧
      LeanFormalizations.Quasicategories.IsFinal spaces.{0}
        (σ.app (op ⦋0⦌) (squareTensorVertex 0 1)) ∧
      σ.app (op ⦋0⦌) (squareTensorVertex 1 1) = spaces.ofKan (KanCat.of B) ∧
      IsTruncatedObject ((0 + 3 : ℕ) : ℤ) (spaces.ofKan (KanCat.of B)) ∧
      IsNConnective (((0 + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (spacesEdge (stdSimplex.isTerminalObj₀.from B)) :=
  exists_isPullbackSquare_kanDelooping (zeroVertex (ZMod 2) 2) 0 kZModTwo_isNConnective
    kZModTwo_isHomotopyTruncated

end
