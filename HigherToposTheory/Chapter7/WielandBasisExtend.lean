module

public import HigherToposTheory.Chapter7.WielandBasisAction

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleBasis
open Exchange

variable {n : ℕ}

/-- Values on the shuffles and complementary representatives determine a unique
equivariant map out of the normalized chains in degree `n`. -/
theorem extend
    {J : Type} {u : J → Chain n} (hc : IsColimit (adapted n J u))
    {V : ModuleCat.{0} (ZMod 2)} (ρ : Exchange.S → (V ⟶ V))
    (idρ : ρ 1 = 𝟙 V) (mulρ : ∀ g h, ρ (g * h) = ρ h ≫ ρ g)
    (d : Fin (n+1) → (R ⟶ V)) (e : J → (R ⟶ V)) :
    ∃! f : C.X n ⟶ V, (∀ g, (N (L g)).f n ≫ f = f ≫ ρ g) ∧
      (∀ p : Fin (n+1), image n p.val ≫ f = d p) ∧ (∀ j, u j ≫ f = e j) := by
  let x := Sum.elim (fun p : Fin (n+1) => image n p.val) u
  let y := Sum.elim d e
  let v := fun z : Exchange.S × (Fin (n+1) ⊕ J) => y z.2 ≫ ρ z.1
  let f : C.X n ⟶ V := Cofan.IsColimit.desc hc v
  have fac (g : Exchange.S) (i : Fin (n+1) ⊕ J) :
      (x i ≫ (N (L g)).f n) ≫ f = y i ≫ ρ g :=
    Cofan.IsColimit.fac hc v (g, i)
  have base (i : Fin (n+1) ⊕ J) : x i ≫ f = y i := by
    simpa only [action_one, idρ, Category.comp_id] using fac 1 i
  refine ⟨f, ⟨?_, fun p => base (.inl p), fun j => base (.inr j)⟩, ?_⟩
  · intro g
    apply Cofan.IsColimit.hom_ext hc
    rintro ⟨h, i⟩
    change (x i ≫ (N (L h)).f n) ≫ (N (L g)).f n ≫ f =
      (x i ≫ (N (L h)).f n) ≫ f ≫ ρ g
    rw [← Category.assoc, Category.assoc (x i), ← action_mul, fac, mulρ,
      ← Category.assoc (x i ≫ _), fac, Category.assoc]
  · rintro k ⟨hk, hd, he⟩
    have val (i : Fin (n+1) ⊕ J) : x i ≫ k = y i := by
      cases i with
      | inl p => exact hd p
      | inr j => exact he j
    apply Cofan.IsColimit.hom_ext hc
    rintro ⟨g, i⟩
    change (x i ≫ (N (L g)).f n) ≫ k = (x i ≫ (N (L g)).f n) ≫ f
    rw [fac, Category.assoc, hk, ← Category.assoc, val]

end HigherToposTheory.WielandTower.ShuffleBasis
