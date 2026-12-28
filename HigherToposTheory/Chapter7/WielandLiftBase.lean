module

public import HigherToposTheory.Chapter7.WielandBasisAdapted
public import HigherToposTheory.Chapter7.WielandBasisExtend
public import HigherToposTheory.Chapter7.WielandExchangeTranslation
public import HigherToposTheory.Chapter7.WielandWalkDifferential

/-!
# Compatible prescriptions on the shuffle basis

An extension must respect the shuffle differential. For the complementary
generators the only obstruction outside positive degrees is the difference
between two translates of the prescribed vertex.
-/

@[expose] public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.ShuffleLift
open Exchange ShuffleBasis

abbrev Target := ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ

/-- An action with prescribed values on the shuffles and sufficient
primitives to extend over the complementary orbits. -/
structure Data (A : Target) where
  ρ : Exchange.S → (A ⟶ A)
  one : ρ 1 = 𝟙 A
  mul : ∀ g h, ρ (g*h) = ρ h ≫ ρ g
  D : (n : ℕ) → ℕ → (R ⟶ A.X n)
  support : ∀ n p, n < p → D n p = 0
  boundary : ∀ n p, p ≤ n+1 → D (n+1) p ≫ A.d (n+1) n =
    (if p = 0 then 0 else D n (p-1) ≫ (ρ a).f n + D n (p-1)) +
    (D n p ≫ (ρ b).f n + D n p)
  vertex : ∀ g, ∃ y : R ⟶ A.X 1, y ≫ A.d 1 0 = D 0 0 ≫ (ρ g).f 0 + D 0 0
  fill : ∀ n (z : R ⟶ A.X (n+1)), z ≫ A.d (n+1) n = 0 →
    ∃ y : R ⟶ A.X (n+2), y ≫ A.d (n+2) (n+1) = z

variable {A : Target} (P : Data A)

/-- A degreewise equivariant extension of the given values. -/
structure Level (n : ℕ) where
  f : C.X n ⟶ A.X n
  equiv : ∀ g, (N (L g)).f n ≫ f = f ≫ (P.ρ g).f n
  value : ∀ p, image n p ≫ f = P.D n p

variable {P} {n : ℕ}

/-- Compatibility of two consecutive levels. -/
def Links (u : Level P n) (v : Level P (n+1)) : Prop :=
  v.f ≫ A.d (n+1) n = C.d (n+1) n ≫ u.f

/-- The boundary images of the next complementary generators admit lifts. -/
def Fillable (u : Level P n) : Prop :=
  ∀ j : Other (n+1), ∃ y : R ⟶ A.X (n+1),
    y ≫ A.d (n+1) n = extra j ≫ C.d (n+1) n ≫ u.f

end HigherToposTheory.WielandTower.ShuffleLift
