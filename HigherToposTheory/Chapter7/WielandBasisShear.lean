module

public import HigherToposTheory.Chapter7.WielandBasisReindex

/-!
# Changing the distinguished generators of normalized permutation chains

Within each translate, add a finite sum of complementary generators to each
distinguished generator. To extend prescribed values, subtract those same
sums of values before using the original coproduct.
-/

public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleBasis

open Exchange

variable {n : ℕ}

/-- A shear by complementary generators preserves the coproduct property. -/
theorem shear {I J G : Type} (f : G × (I ⊕ J) → Chain n) (terms : I → Finset J)
    (h : IsColimit (fan f)) :
    Nonempty (IsColimit (fan (fun z : G × (I ⊕ J) =>
      f z + Sum.elim (fun i => ∑ j ∈ terms i, f (z.1, Sum.inr j)) (fun _ => 0) z.2))) := by
  let adjust (s : Cofan (fun _ : G × (I ⊕ J) => R)) (z : G × (I ⊕ J)) : R ⟶ s.pt :=
    s.inj z - Sum.elim (fun i => ∑ j ∈ terms i, s.inj (z.1, Sum.inr j)) (fun _ => 0) z.2
  let extend (s : Cofan (fun _ : G × (I ⊕ J) => R)) : C.X n ⟶ s.pt :=
    Cofan.IsColimit.desc h (adjust s)
  have fac (s : Cofan (fun _ : G × (I ⊕ J) => R)) (z : G × (I ⊕ J)) :
      f z ≫ extend s = adjust s z :=
    Cofan.IsColimit.fac h (adjust s) z
  refine ⟨Cofan.IsColimit.mk _ extend ?_ ?_⟩
  · rintro s ⟨g, i | j⟩ <;>
      simp [fan, Preadditive.add_comp, Preadditive.sum_comp, fac] <;> simp [adjust]
  · intro s m hm
    change C.X n ⟶ s.pt at m
    have right (g : G) (j : J) : f (g, Sum.inr j) ≫ m = s.inj (g, Sum.inr j) := by
      simpa [fan] using hm (g, Sum.inr j)
    apply Cofan.IsColimit.hom_ext h
    rintro ⟨g, i | j⟩
    · change f (g, Sum.inl i) ≫ m = f (g, Sum.inl i) ≫ _
      rw [fac]
      apply eq_sub_of_add_eq
      simpa [fan, Preadditive.add_comp, Preadditive.sum_comp, right] using hm (g, Sum.inl i)
    · change f (g, Sum.inr j) ≫ m = f (g, Sum.inr j) ≫ _
      rw [fac, right]
      simp [adjust]

end HigherToposTheory.WielandTower.ShuffleBasis
