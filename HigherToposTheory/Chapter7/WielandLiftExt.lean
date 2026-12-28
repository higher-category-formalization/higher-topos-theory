module

public import HigherToposTheory.Chapter7.WielandBasisAdapted

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {n : ℕ}

/-- Equivariant maps agree if they agree on the shuffles and the complementary
orbit representatives. -/
theorem hom_ext {V : ModuleCat.{0} (ZMod 2)} (ρ : Exchange.S → (V ⟶ V))
    (f g : C.X n ⟶ V)
    (hf : ∀ a, (N (L a)).f n ≫ f = f ≫ ρ a)
    (hg : ∀ a, (N (L a)).f n ≫ g = g ≫ ρ a)
    (hd : ∀ p : Fin (n+1), image n p.val ≫ f = image n p.val ≫ g)
    (he : ∀ j : Other n, extra j ≫ f = extra j ≫ g) : f = g := by
  obtain ⟨hc⟩ := adapted_colimit n
  apply Cofan.IsColimit.hom_ext hc
  rintro ⟨a, i⟩
  let x := Sum.elim (fun p : Fin (n+1) => image n p.val) extra i
  have hx : x ≫ f = x ≫ g := by
    cases i with
    | inl p => exact hd p
    | inr j => exact he j
  change (x ≫ (N (L a)).f n) ≫ f = (x ≫ (N (L a)).f n) ≫ g
  rw [Category.assoc, Category.assoc, hf, hg, ← Category.assoc, ← Category.assoc, hx]

end HigherToposTheory.WielandTower.ShuffleLift
