module

public import HigherToposTheory.Chapter7.WielandFreeModule

/-!
# Values on free unstable generators

For the Sullivan argument in HTT Warning 7.2.2.31, a map out of a free resolution
term is determined by one value per generator. Indexing by generators keeps
the choices independent even when several generators have the same degree.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type}

private theorem hom_eq_of_map_eq {M N : UnstableModule} (f g : M.Hom N)
    (h : ∀ k v, f.map k v = g.map k v) : f = g := by
  cases f
  cases g
  rw [SquareAction.Hom.mk.injEq]
  exact funext fun k => LinearMap.ext (h k)

/-- Free extension is inverse to evaluation on the distinguished generators. -/
noncomputable def freeValueEquiv (d : ι → ℕ) (M : UnstableModule) :
    (∀ i, M.grade (d i)) ≃ (freeOn d).Hom M where
  toFun := freeLift d M
  invFun f i := f.map (d i) (freeGen d i)
  left_inv x := funext (freeLift_gen d M x)
  right_inv f := hom_eq_of_map_eq _ f (free_ext d M _ f (freeLift_gen d M _))

/-- Evaluating the extension at a generator recovers its assigned value. -/
theorem freeValueEquiv_gen (d : ι → ℕ) (M : UnstableModule) (x : ∀ i, M.grade (d i)) (i : ι) :
    (freeValueEquiv d M x).map (d i) (freeGen d i) = x i :=
  freeLift_gen d M x i

/-- The zero family extends to zero on every element in every grade. -/
theorem freeValueEquiv_zero (d : ι → ℕ) (M : UnstableModule) (k : ℕ) (v : (freeOn d).grade k) :
    (freeValueEquiv d M (fun _ => 0)).map k v = 0 := by
  let z : (freeOn d).Hom M := ⟨fun _ => 0, by intros; simp⟩
  exact free_ext d M (freeValueEquiv d M (fun _ => 0)) z
    (freeValueEquiv_gen d M (fun _ => 0)) k v

end HigherToposTheory.WielandTower
