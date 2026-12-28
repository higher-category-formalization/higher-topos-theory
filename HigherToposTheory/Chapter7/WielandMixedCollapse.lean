module

public import HigherToposTheory.Chapter7.WielandMixedFlip
import HigherToposTheory.Chapter7.WielandOneSpine

/-!
# Simultaneous collapse of a common zero edge

For HTT Warning 7.2.2.31, a fixed interior face has a zero edge in both
coordinates. The same degeneracy must witness this for the pair.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplexCategory

/-- Collapsing a common zero edge fixes both coordinates of the product simplex. -/
theorem mixed_collapse {m : ℕ} (x y : (EM 1) _⦋m⦌) (i : Fin m)
    (hx : x.1.1 (SimplexCategory.mkOfSucc i) = 0)
    (hy : y.1.1 (SimplexCategory.mkOfSucc i) = 0) :
    ∃ θ : ⦋m⦌ ⟶ ⦋m⦌, ¬ Function.Injective θ.toOrderHom ∧
      (EM 1 ⊗ EM 1).map θ.op (x, y) = (x, y) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let θ := SimplexCategory.σ i ≫ SimplexCategory.δ i.succ
    have fixed (a : Fin (n + 2)) (ha : a ≠ i.succ) : θ.toOrderHom a = a :=
      Fin.succ_succAbove_predAbove ha
    have moved : θ.toOrderHom i.succ = i.castSucc := by
      change i.succ.succAbove (i.predAbove i.succ) = i.castSucc
      rw [Fin.predAbove_succ_self, Fin.succAbove_succ_self]
    refine ⟨θ, fun hinj => i.castSucc_lt_succ.ne
      (hinj ((fixed _ i.castSucc_lt_succ.ne).trans moved.symm)), ?_⟩
    have preserves (z : (EM 1) _⦋n + 1⦌) (hz : z.1.1 (mkOfSucc i) = 0) :
        (EM 1).map θ.op z = z := by
      apply one_spine_ext
      intro j
      change z.1.1 (mkOfSucc j ≫ θ) = z.1.1 (mkOfSucc j)
      by_cases h : j = i
      · subst j
        rw [SimplexCategory.Hom.ext_one_left (mkOfSucc i ≫ θ)
          (mkOfLe i.castSucc i.castSucc le_rfl) (fixed _ i.castSucc_lt_succ.ne) moved,
          one_loop, hz]
      have hj := fixed j.succ (fun he => h (Fin.succ_injective _ he))
      by_cases e : j.castSucc = i.succ
      · have le : i.succ ≤ j.succ := e ▸ j.castSucc_le_succ
        have tri := one_triangle z i.castSucc i.succ j.succ i.castSucc_le_succ le
        rw [SimplexCategory.Hom.ext_one_left (mkOfSucc j ≫ θ)
          (mkOfLe i.castSucc j.succ (i.castSucc_le_succ.trans le))
          ((congrArg θ.toOrderHom e).trans moved) hj,
          SimplexCategory.Hom.ext_one_left (mkOfSucc j) (mkOfLe i.succ j.succ le) e rfl]
        change z.1.1 (mkOfLe i.castSucc i.succ i.castSucc_le_succ) = 0 at hz
        rwa [hz, zero_add] at tri
      rw [SimplexCategory.Hom.ext_one_left (mkOfSucc j ≫ θ) (mkOfSucc j) (fixed _ e) hj]
    exact Prod.ext (preserves x hx) (preserves y hy)

end HigherToposTheory.WielandTower
