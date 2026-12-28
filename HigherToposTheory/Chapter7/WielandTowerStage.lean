module

public import HigherToposTheory.Chapter7.WielandCochainVanishing

/-!
# Vanishing at each stage of a tower

The obstruction diagram on p. 186 of
[Strom, Theorem 19](https://www.impan.pl/shop/en/publication/transaction/download/product/88690#page=16)
is used here with the cochains of a supplied resolution. The intended stages
are pointed homotopy classes, but only their distinguished elements are needed.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

universe u

/-- Every coherent family is distinguished at every stage. Exactness gives a
representative under `α` once the preceding stage is distinguished. The lift to
the next stage forces its obstruction under `β` to vanish. The two conditions
on `α` at zero and on differentials are stated pointwise, like `Resolution.Boundary`. -/
theorem stage_eq {M : UnstableModule} (R : Resolution M) {D : ℕ}
    (hM : ∀ k, D < k → Subsingleton (M.grade k)) (t : ℕ)
    {Y : ℕ → Type u} (y f : ∀ s, Y s) (down : ∀ s, Y (s + 1) → Y s)
    (hf : ∀ s, down s (f (s + 1)) = f s)
    (α : ∀ s, (R.P s).Hom (positivePolynomialTensor (single (s + t))) → Y s)
    (β : ∀ s, Y s → (R.P (s + 1)).Hom (positivePolynomialTensor (single (s + t))))
    (hα₀ : Function.Surjective (α 0))
    (hα : ∀ s z, down s z = y s → ∃ a, α (s + 1) a = z)
    (hβ : ∀ s z k x, (β s (down s z)).map k x = 0)
    (hβα : ∀ s a k x, (β s (α s a)).map k x = a.map k ((R.d s).map k x))
    (hz : ∀ a : (R.P 0).Hom (positivePolynomialTensor (single (0 + t))),
      (∀ k x, a.map k x = 0) → α 0 a = y 0)
    (hd : ∀ s (b : (R.P s).Hom (positivePolynomialTensor (single (s + 1 + t))))
      (a : (R.P (s + 1)).Hom (positivePolynomialTensor (single (s + 1 + t)))),
      (∀ k x, b.map k ((R.d s).map k x) = a.map k x) → α (s + 1) a = y (s + 1)) :
    ∀ s, f s = y s := by
  have boundary (s : ℕ) (a : (R.P s).Hom (positivePolynomialTensor (single (s + t))))
      (ha : α s a = f s) : R.Boundary s a := by
    apply R.single_boundary hM s t a
    intro k x
    rw [← hβα, ha, ← hf s]
    exact hβ s _ k x
  intro s
  induction s with
  | zero =>
    obtain ⟨a, ha⟩ := hα₀ (f 0)
    exact ha.symm.trans (hz a (boundary 0 a ha))
  | succ s ih =>
    obtain ⟨a, ha⟩ := hα s _ ((hf s).trans ih)
    obtain ⟨b, hb⟩ := boundary (s + 1) a ha
    exact ha.symm.trans (hd s b a hb)

end HigherToposTheory.WielandTower
