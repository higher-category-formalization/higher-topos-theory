module

public import HigherToposTheory.Chapter7.WielandOneTriangle

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A simplex of the normalized cocycle model of `K(ℤ/2, 1)` is determined by
its values on consecutive edges. -/
theorem one_spine_ext {k : ℕ} (x y : (EM 1) _⦋k⦌)
    (h : ∀ i : Fin k, x.1.1 (SimplexCategory.mkOfSucc i) =
      y.1.1 (SimplexCategory.mkOfSucc i)) : x = y := by
  -- Fix the left endpoint and extend the interval one edge at a time.
  have edge (a b : Fin (k + 1)) (hab : a ≤ b) :
      x.1.1 (SimplexCategory.mkOfLe a b hab) = y.1.1 (SimplexCategory.mkOfLe a b hab) := by
    obtain ⟨b, hb⟩ := b
    change a.val ≤ b at hab
    induction b, hab using Nat.le_induction with
    | base => exact (one_loop x a).trans (one_loop y a).symm
    | succ b hab ih =>
      let i : Fin k := ⟨b, by omega⟩
      exact (one_triangle x a i.castSucc i.succ hab i.castSucc_le_succ).trans <|
        (congrArg₂ (· + ·) (ih (by omega)) (h i)).trans
          (one_triangle y a i.castSucc i.succ hab i.castSucc_le_succ).symm
  apply Subtype.ext
  apply Subtype.ext
  funext θ
  have hθ := θ.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have e : θ = SimplexCategory.mkOfLe (θ.toOrderHom 0) (θ.toOrderHom 1) hθ :=
    SimplexCategory.Hom.ext_one_left _ _
  rw [e]
  exact edge _ _ hθ

end HigherToposTheory.WielandTower
