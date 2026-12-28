module

public import HigherToposTheory.Chapter7.WielandLoopSides
public import HigherToposTheory.Chapter7.WielandRelCylinder

/-!
# Interchanging loop and homotopy parameters

For the Sullivan argument in HTT Warning 7.2.2.31, a relative homotopy of
loops must be read as a loop parametrized by a homotopy.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y : SSet.{0}}

/-- Swap the two intervals, leaving the source coordinate fixed. -/
noncomputable def loopShuffle (X : SSet.{0}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ (X ⊗ Δ[1]) ⊗ Δ[1] :=
  (α_ X Δ[1] Δ[1]).hom ≫ X ◁ (β_ Δ[1] Δ[1]).hom ≫ (α_ X Δ[1] Δ[1]).inv

theorem loopShuffle_naturality (f : X ⟶ Y) :
    (f ▷ Δ[1]) ▷ Δ[1] ≫ loopShuffle Y = loopShuffle X ≫ (f ▷ Δ[1]) ▷ Δ[1] := rfl

theorem loopShuffle_involutive (X : SSet.{0}) :
    loopShuffle X ≫ loopShuffle X = 𝟙 _ := rfl

/-- After interchanging the parameters of a relative cylinder, the last
interval traces a loop and the middle interval runs from `H` to `K`. -/
theorem loopShuffle_spec {x : X _⦋0⦌} {y : Y _⦋0⦌} {H K : X ⊗ Δ[1] ⟶ Y}
    {T : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ Y} (hH : IsLoopAt x y H)
    (h₀ : ι₀ ≫ T = H) (h₁ : ι₁ ≫ T = K)
    (hA : (loopSides x).ι ▷ Δ[1] ≫ T = fst _ _ ≫ (loopSides x).ι ≫ H) :
    ι₀ ≫ loopShuffle X ≫ T = SSet.const y ∧
    ι₁ ≫ loopShuffle X ≫ T = SSet.const y ∧
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ▷ Δ[1] ≫ loopShuffle X ≫ T = SSet.const y ∧
    (ι₀ : X ⟶ X ⊗ Δ[1]) ▷ Δ[1] ≫ loopShuffle X ≫ T = H ∧
    (ι₁ : X ⟶ X ⊗ Δ[1]) ▷ Δ[1] ≫ loopShuffle X ≫ T = K := by
  rw [(isLoopAt_iff x y H).mp hH, comp_const] at hA
  have side {Z : SSet.{0}} (i : Z ⟶ X ⊗ Δ[1]) (hi : Subcomplex.range i ≤ loopSides x) :
      i ▷ Δ[1] ≫ T = SSet.const y := by
    have e := congrArg (fun f => Subcomplex.lift i hi ▷ Δ[1] ≫ f) hA
    rw [← Category.assoc, ← comp_whiskerRight, Subcomplex.lift_ι, comp_const] at e
    exact e
  refine ⟨side ι₀ (le_sup_left.trans le_sup_left), side ι₁ (le_sup_right.trans le_sup_left),
    ?_, h₀, h₁⟩
  change (β_ Δ[1] Δ[1]).hom ≫ lift (SSet.const x) (𝟙 (Δ[1] : SSet.{0})) ▷ Δ[1] ≫ T = _
  rw [side _ le_sup_right, comp_const]

end HigherToposTheory.WielandTower
