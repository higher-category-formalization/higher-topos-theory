module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

public section

open CategoryTheory Simplicial

namespace HigherToposTheory.WielandTower.GridNormal

/-- If both projections repeat across an edge, collapsing its terminal vertex
onto its initial vertex preserves both projections. -/
theorem collapse {n : ℕ} {k l : SimplexCategory} (α : ⦋n⦌ ⟶ k) (β : ⦋n⦌ ⟶ l)
    (i j : Fin (n + 1)) (h : i.val + 1 = j.val)
    (ha : α.toOrderHom i = α.toOrderHom j) (hb : β.toOrderHom i = β.toOrderHom j) :
    ∃ θ : ⦋n⦌ ⟶ ⦋n⦌, ¬ Mono θ ∧ θ ≫ α = α ∧ θ ≫ β = β := by
  let f : Fin (n + 1) →o Fin (n + 1) :=
    ⟨fun x => if x = j then i else x, by
      intro x y hxy
      dsimp only
      split_ifs <;> omega⟩
  have hf (x) : f x = if x = j then i else x := rfl
  refine ⟨SimplexCategory.mkHom f, ?_, ?_, ?_⟩
  · intro hm
    have hij : i ≠ j := by omega
    apply hij
    apply SimplexCategory.mono_iff_injective.mp hm
    change f i = f j
    simp [hf, hij]
  · ext x : 3
    change α.toOrderHom (f x) = α.toOrderHom x
    by_cases hx : x = j <;> simp [hf, hx, ha]
  · ext x : 3
    change β.toOrderHom (f x) = β.toOrderHom x
    by_cases hx : x = j <;> simp [hf, hx, hb]

end HigherToposTheory.WielandTower.GridNormal
