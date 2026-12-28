module

public import HigherToposTheory.Chapter7.WielandTupleJoin
public import HigherToposTheory.Chapter7.WielandCartanPure

/-!
# Summing the polynomial block of a labelled tuple

Identifying the first `a` variables with the polynomial variable adds the
coefficients of all first blocks of the prescribed mass. The last `b`
variables remain labelled.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares

/-- Join at fixed total degree, retaining the underlying append definitionally. -/
def joinAt {a b d : ℕ} (l : Fin (d + 1)) (x : Level a (d - l.val)) (y : Level b l.val) :
    Level (a + b) d :=
  ⟨(joinLevel x y).val, (joinLevel x y).property.trans (Nat.sub_add_cancel (Nat.le_of_lt_succ l.isLt))⟩

/-- Sum over all heights of the polynomial block, keeping the other block fixed. -/
noncomputable def joinMap (a b d : ℕ) :
    (Level (a + b) d → ZMod 2) →ₗ[ZMod 2] TensorGrade (tupleAction b) d where
  toFun f l y := ∑ x : Level a (d - l.val), f (joinAt l x y)
  map_add' f g := by
    funext l y
    simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' c f := by
    funext l y
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]

theorem joinMap_apply (a b d : ℕ) (f : Level (a + b) d → ZMod 2)
    (l : Fin (d + 1)) (y : Level b l.val) :
    joinMap a b d f l y = ∑ x : Level a (d - l.val), f (joinAt l x y) := rfl

/-- The last block's mass indexes a disjoint decomposition of the source level. -/
noncomputable def joinLevelEquiv (a b d : ℕ) :
    (Σ l : Fin (d + 1), Level a (d - l.val) × Level b l.val) ≃ Level (a + b) d := by
  refine Equiv.ofBijective (fun p => joinAt p.1 p.2.1 p.2.2) ⟨?_, ?_⟩
  · rintro ⟨l, x, y⟩ ⟨m, u, v⟩ h
    have e : (x.val, y.val) = (u.val, v.val) :=
      (Fin.appendEquiv a b).injective (congrArg Subtype.val h)
    have hl : l = m := Fin.ext (y.property.symm.trans
      ((congrArg mass (congrArg Prod.snd e)).trans v.property))
    subst m
    exact congrArg (Sigma.mk l) (Prod.ext (Subtype.ext (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e)))
  · intro z
    obtain ⟨u, v, huv, hm⟩ := exists_append_mass z.val
    rw [z.property] at hm
    exact ⟨⟨⟨mass v, by omega⟩, ⟨u, by dsimp; omega⟩, ⟨v, rfl⟩⟩, Subtype.ext huv⟩

/-- Sum by last-block degree and then independently over both blocks. -/
theorem sum_joinLevel (a b d : ℕ) {M : Type*} [AddCommMonoid M]
    (f : Level (a + b) d → M) :
    ∑ z, f z = ∑ l : Fin (d + 1), ∑ x : Level a (d - l.val), ∑ y : Level b l.val,
      f (joinAt l x y) := by
  rw [← (joinLevelEquiv a b d).sum_comp f, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

/-- The product of all labelled variables maps to the pure tensor with
polynomial factor of degree `a` and all remaining heights zero. -/
theorem joinMap_one (a b : ℕ) :
    joinMap a b (a + b) (fun _ => 1) =
      tensorPure (tupleAction b) (a + b) ⟨b, by omega⟩ (fun _ => 1) := by
  funext l
  rw [tensorPure, LinearMap.single_apply]
  by_cases h : l = ⟨b, by omega⟩
  · subst l
    rw [Pi.single_eq_same]
    funext y
    rw [joinMap_apply]
    let z : Level a (a + b - b) := ⟨0, by simp [mass]⟩
    refine Fintype.sum_eq_single z (fun x hx => ?_)
    have hlt := mass_strictMono (show z.val < x.val from
      lt_of_le_of_ne (fun _ => Nat.zero_le _) (fun e => hx (Subtype.ext e.symm)))
    rw [z.property, x.property] at hlt
    exact (lt_irrefl _ hlt).elim
  · rw [Pi.single_eq_of_ne h]
    funext y
    rw [joinMap_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    have lower {n d : ℕ} (v : Level n d) : n ≤ d := by
      have e := mass_mono (show (0 : Fin n → ℕ) ≤ v.val from fun _ => Nat.zero_le _)
      rw [v.property] at e
      simpa [mass] using e
    have := lower x
    have := lower y
    exact (h (Fin.ext (by dsimp; omega))).elim

end HigherToposTheory.WielandUnstableSquares
